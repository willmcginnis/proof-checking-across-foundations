/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance 0.4.0 (0.4.0: larger keys, and a control reads whose refusal it is from where the error came from; 0.3.0: more tries for the name numbers). UNTRUSTED (it drives `Produce.lean`).
-/
import KernelAcceptance.Produce

/-!
# The driver command

`#accept_subject decls [only …] [max n] [lie arg|inst|k] [control …] [limit ms] [into Name]` stores the constants of `decls : List FDecl` in order
(`Out.V k`, `Out.ci k`, …) and proves `Out.ok k`, the fragment's `ThmOk`/`DefOk`/`IndOk`, for the declarations
asked (all by default), printing one line each. The theorems go into the namespace `KernelAcceptance.Out`, or
the one named by `into`; `limit` gives up on a declaration the producer works on for longer. With the environment
variable KA_PROGRESS set, every line also goes to that file at once.
-/

set_option autoImplicit false

namespace KernelAcceptance.Producer

open Lean Elab Command

/-- The modulus of the names' keys: a prime, 2^61 - 1. -/
def keyModulus : Nat := 2305843009213693951

/-- A base that gives the names distinct keys. -/
def findKey (names : List String) (p : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, b =>
    let ks := names.map (nkey b p)
    let s : Std.HashSet Nat := ks.foldl (·.insert ·) {}
    if s.size == names.length then some b else findKey names p f (b + 2)

unsafe def evalDecls (n : Lean.Name) : CoreM (List Checker.Translate.FDecl) := do
  match (← getEnv).evalConst (List Checker.Translate.FDecl) (← getOptions) n with
  | .ok v => return v
  | .error e => throwError e

@[implemented_by evalDecls] opaque evalDecls' (n : Lean.Name) : CoreM (List Checker.Translate.FDecl)

/-- The elements of a list literal. -/
partial def listElems (e : LE) : List LE :=
  match e with
  | .letE _ _ v b _ => listElems (b.instantiate1 v)
  | .mdata _ e => listElems e
  | _ => if e.isAppOfArity ``List.cons 3 then e.getArg! 1 :: listElems (e.getArg! 2) else []

/-- What the comparisons of a declaration were about, most frequent heads first (a report, nothing more). -/
def hot [Ns] : M String := do
  let s ← get
  let nm (e : Nat) : M String := do
    let h ← headOf e
    match ← nd h with
    | .const c _ => return c
    | .bvar i => return s!"#{i}"
    | .sort _ => return "Sort"
    | .lam .. => return "λ"
    | .pi .. => return "Π"
    | _ => return "?"
  let mut m : Std.HashMap String Nat := {}
  for ((_, a, b, sp), r) in s.mQ.toList do
    let k := s!"{← nm a}~{← nm b}{if sp then "/spec" else ""}{if r.isSome then "" else "/no"}"
    m := m.insert k (m.getD k 0 + 1)
  let l := (m.toArray.qsort fun x y => x.2 > y.2).toList.take 25
  return s!"infer={s.mJ.size} types={s.mTy.size} compare={s.mQ.size} core={s.mCore.size} step={s.mStep.size} terms={s.nodes.size} contexts={s.ctxs.size}; {l.map fun x => s!"{x.1}:{x.2}"}"

/-- `#accept_subject decls` proves that the declarations `decls : List FDecl` pass con-leche's checks, one theorem per declaration (not that `ProvedCore.run` accepts them).

* `only "a" "b"`: only these declarations (each name has to be found); `max n`: only the first `n` records;
* `lie arg|inst|k|said`: a producer that is wrong in that way, for the controls (`said`: it throws the kernel's words itself);
* `control accepted|producer|kernel "text"`: what has to happen to every declaration asked, else the command fails:
  `accepted`, all accepted; `producer`, all refused by the producer (a reason of its own, not a time limit);
  `kernel`, all refused by the kernel's type check (a kernel stack or time limit is no refusal). Whose refusal it is is read
  from where the error came from (`kernelMark`, set where a declaration is submitted), not from its words; with a text,
  each refusal has to contain it as well. Keeps nothing;
* `limit ms`: give up on a declaration the producer works on for longer;
* `into Name`: the namespace of the theorems (default `KernelAcceptance.Out`). -/
syntax (name := acceptSubject) "#accept_subject " ident (&" only" str+)? (&" max" num)? (&" lie" ident)? (&" control" ident (str)?)? (&" limit" num)? (&" into" ident)? : command

@[command_elab acceptSubject] def elabAccept : CommandElab := fun stx => do
  let id := stx[1]
  let only : Option (Array String) := if stx[2].isNone then none else some (stx[2][1].getArgs.map fun s => s.isStrLit?.getD "")
  let mx : Option Nat := if stx[3].isNone then none else stx[3][1].isNatLit?
  let lie : String := if stx[4].isNone then "" else stx[4][1].getId.toString
  let control : String := if stx[5].isNone then "" else stx[5][1].getId.toString
  let wantedText : String := if stx[5].isNone || stx[5][2].isNone then "" else stx[5][2][0].isStrLit?.getD ""
  let limit : Nat := if stx[6].isNone then 0 else stx[6][1].isNatLit?.getD 0
  let _ns : Ns := ⟨if stx[7].isNone then `KernelAcceptance.Out else stx[7][1].getId⟩
  let progress ← IO.getEnv "KA_PROGRESS"
  let early := (← IO.getEnv "KA_LATE").isNone
  let note (s : String) : IO Unit := do
    if let some f := progress then
      let h ← IO.FS.Handle.mk f .append
      h.putStrLn s
  let say (s : String) : IO Unit := do IO.println s; note s
  liftCoreM do
    let env0 ← getEnv
    let declsName ← resolveGlobalConstNoOverload id
    let ds ← evalDecls' declsName
    let some (.defnInfo dv) := (← getEnv).find? declsName | throwError "the subject is not a definition"
    let dEs := (listElems dv.value).toArray
    unless dEs.size == ds.length do throwError "the subject is not a list literal"
    let ds := match mx with | some n => ds.take n | none => ds
    let names := ds.flatMap fun d => match members d with | .ok l => l.map (·.1) | .error _ => []
    let p := keyModulus
    let some b := findKey names p 100 131 | throwError "no base found"
    say s!"SUBJECT {id.getId}: {ds.length} records, {names.length} constants, key base {b} modulus {p}"
    let go : M Unit := do
      startEnv b p names
      let mut i := 0
      let mut okN := 0; let mut bad := 0; let mut skipped := 0; let mut byKernel := 0; let mut byLimit := 0; let mut otherText := 0
      let mut pMs := 0; let mut kMs := 0; let mut objs := 0; let mut lMs := 0; let mut eMs := 0; let mut stMs := 0
      let mut left := only.map (·.size)
      let mut pos : Array Nat := #[]
      let mut fMs := 0
      for d in ds do
        let nm := match d with | .defn c _ => c.name | .thm c _ => c.name | .induct (t :: _) .. => t.c.name | _ => "?"
        let wanted := match only with | none => true | some l => l.contains nm
        let a := (← get).size
        pos := pos.push a
        let mut stored := false
        if wanted then
          let saved ← getEnv
          let tStart ← IO.monoMsNow
          fresh
          modify fun s => { s with cfg := { lieArg := lie == "arg", lieInst := lie == "inst", lieK := lie == "k", lieSaid := lie == "said", early }
                                   deadline := if limit == 0 then 0 else tStart + limit }
          let savedS ← get
          note s!"START {i} {nm}"
          try
            let r ← match d with
              | .induct .. => some <$> checkBlock d dEs[i]!
              | _ => check d dEs[i]!
            stored := d matches .induct ..
            let t2 ← IO.monoMsNow
            faith i a d dEs[i]!
            if (← IO.monoMsNow) - tStart > 1000 then note s!"  took {(← IO.monoMsNow) - tStart} ms: {← hot}"
            fMs := fMs + ((← IO.monoMsNow) - t2)
            match r with
            | none => skipped := skipped + 1; say s!"SKIP {i} {nm} (inductive block)"
            | some r =>
              okN := okN + 1; pMs := pMs + r.produceMs; kMs := kMs + r.kernelMs; objs := objs + r.objs; lMs := lMs + r.linkMs
              say s!"OK {i} {r.name} thm={r.isThm} produce_ms={r.produceMs} aux_ms={r.auxMs} kernel_ms={r.kernelMs} link_ms={r.linkMs} objs={r.objs}"
          catch e =>
            bad := bad + 1
            note s!"  failed after {(← IO.monoMsNow) - tStart} ms: {← hot}"
            let msg := (← e.toMessageData.toString).replace "\n" " "
            let has (t : String) : Bool := (msg.splitOn t).length > 1
            unless wantedText == "" || has wantedText do otherText := otherText + 1
            if e.toMessageData.hasTag (· == kernelMark) then
              if has "(kernel) application type mismatch" || has "(kernel) declaration type mismatch" || has "(kernel) function expected" then
                byKernel := byKernel + 1
              else byLimit := byLimit + 1
            else if has "out of time" || has "maximum recursion" || has "heartbeats" then byLimit := byLimit + 1
            say s!"FAIL {i} {nm}: {msg.take 700} [recursors met: {(← get).iotaMissed.toList.map (·.1)}]"
            setEnv saved
            set savedS
          (← IO.getStdout).flush
          if let some n := left then
            left := some (n - 1)
            if n == 1 then break
        let t0 ← IO.monoMsNow
        unless stored do storeDecl d
        stMs := stMs + ((← IO.monoMsNow) - t0)
        let t1 ← IO.monoMsNow
        -- the environment the subject's own declaration leaves
        let step := mkApp2 (mkConst ``Fragment.applyAll) (mkApp2 (mkConst ``ProvedCore.toDecls) dEs[i]! (mkConst ``ProvedCore.Outcome.accepted)) (V a)
        let vb := V (← get).size
        addThm (thmName "env" i) (eqE envTy step vb) (reflE envTy vb)
        eMs := eMs + ((← IO.monoMsNow) - t1)
        i := i + 1
      let t3 ← IO.monoMsNow
      if only.isNone && mx.isNone && bad == 0 && skipped == 0 && control == "" then
        assemble dEs (pos.push (← get).size)
        say s!"ASSEMBLED listOk0 and listFaith0 in {(← IO.monoMsNow) - t3} ms; faith_ms={fMs}"
      say s!"TOTAL ok={okN} failed={bad} blocks_skipped={skipped} produce_ms={pMs} kernel_ms={kMs} aux_ms={(← get).auxMs} store_ms={stMs} link_ms={lMs} env_step_ms={eMs} objs={objs} terms={(← get).nodes.size}"
      let asked := match only with | some l => l.size == okN + bad + skipped | none => true
      let good := asked && match control with
        | "" => bad == 0
        | "accepted" => bad == 0 && okN > 0
        | "producer" => okN == 0 && bad > 0 && byKernel == 0 && byLimit == 0 && otherText == 0
        | "kernel" => okN == 0 && bad > 0 && byKernel == bad && otherText == 0
        | _ => false
      say s!"CONTROL want={control} ok={okN} refused={bad} by_kernel={byKernel} by_limit={byLimit} with_another_text={otherText} all_names_found={asked} as_wanted={good}"
      unless good do throwError "not as wanted: ok={okN} refused={bad} by_kernel={byKernel} by_limit={byLimit} with_another_text={otherText} all_names_found={asked}"
    let ((), _) ← go.run {}
    -- a control keeps nothing
    if control != "" then setEnv env0

end KernelAcceptance.Producer
