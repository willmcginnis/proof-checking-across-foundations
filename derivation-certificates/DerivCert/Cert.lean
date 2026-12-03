import DerivCert.Formula

/-!
# DerivCert.Cert (derivation-certificates)

The certificate format (lemma-node form: a step may cite an earlier entry as a lemma; the
types `Step` and `Entry` are fixed) and the boolean checker `check`.

A certificate for one entry is a list of lines. Each line's formula is computed from earlier lines
of the same entry only (and from entries before this one in the library): the lines computed so
far are a list, and a line reference `i` is looked up in it, so a reference to the line itself or
to a later line finds nothing and the entry is rejected. Likewise `lem k` looks `k` up in the
entries before this one. Each lookup's `Option` is matched once (`optBind`), and every match in
this file is exhaustive and non-overlapping.

`check` is not part of what a reader must trust: `check_sound` (Sound.lean) is about every library
it accepts.
-/

namespace DerivCert

inductive Step where
  | taut  (p : Formula Nat)
  | add   (p q : Formula Nat)
  | perm  (p q : Formula Nat)
  | assoc (p q r : Formula Nat)
  | sum   (p q r : Formula Nat)
  | mp    (i j : Nat)          -- absolute indices of earlier lines of this entry: minor premise i, implication j
  | hyp   (k : Nat)            -- the entry's k-th premise (0-based)
  | lem   (k : Nat) (σ : List (Formula Nat)) (prems : List Nat)
      -- library entry k (0-based, must be < this entry's index), letter i ↦ σ.getD i (.var i),
      -- prems: absolute indices of earlier lines proving its premises, instantiated, in order

structure Entry where
  name  : String               -- for reading only; check ignores it
  hyps  : List (Formula Nat)
  goal  : Formula Nat
  steps : List Step

/-! ## Helpers: lookups and one-time `Option` matches -/

/-- The `n`-th element of a list (0-based), `none` past the end. -/
def lookup {β : Type} : List β → Nat → Option β
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, n + 1 => lookup l n

/-- The `n`-th element of a list, or `d` past the end (`List.getD`'s meaning). -/
def listGetD {β : Type} : List β → Nat → β → β
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, n + 1, d => listGetD l n d

/-- A `lem` step's substitution: letter `i` ↦ `σ.getD i (.var i)`. -/
def instOf (σ : List (Formula Nat)) : Nat → Formula Nat := fun i => listGetD σ i (.var i)

/-- Bind on `Option`, matching its first argument once. -/
def optBind {β γ : Type} : Option β → (β → Option γ) → Option γ
  | none, _ => none
  | some b, g => g b

/-- `Option` to `Bool` through `g`, `false` on `none`. -/
def boolOf {β : Type} : Option β → (β → Bool) → Bool
  | none, _ => false
  | some b, g => g b

/-- The last element of `a :: l`. -/
def lastD {β : Type} : β → List β → β
  | a, [] => a
  | _, b :: l => lastD b l

/-! ## Lines -/

/-- `mp` with minor premise `a` and implication `.or x b`: `b` if `x` is `.neg a`. -/
def mpNeg (a : Formula Nat) : Formula Nat → Formula Nat → Option (Formula Nat)
  | .var _, _ => none
  | .neg a', b => cond (Formula.beq a a') (some b) none
  | .or _ _, _ => none

/-- `mp` with minor premise `a` and implication `g`: the consequent if `g` is `Formula.imp a _`. -/
def mpResult (a : Formula Nat) : Formula Nat → Option (Formula Nat)
  | .var _ => none
  | .neg _ => none
  | .or x b => mpNeg a x b

/-- One premise of a `lem` step: the line looked up (`o`) must equal the instantiated premise
`h`, and the remaining premises must match (`rest`). -/
def premStep (o : Option (Formula Nat)) (h : Formula Nat) (rest : Bool) : Bool :=
  boolOf o (fun f => Formula.beq f h && rest)

/-- The premise lines `prems` prove the instantiated premises `hs`, in order and in number. -/
def matchPrems (lines : List (Formula Nat)) : List Nat → List (Formula Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | i :: is, h :: hs => premStep (lookup lines i) h (matchPrems lines is hs)

/-- The formula a line proves, from the earlier entries `prev`, the entry's premises `hyps` and
the earlier lines `lines` of this entry; `none` if the line is wrong. -/
def stepLine (prev : List Entry) (hyps : List (Formula Nat)) (lines : List (Formula Nat)) :
    Step → Option (Formula Nat)
  | .taut p => some (Formula.imp (.or p p) p)
  | .add p q => some (Formula.imp q (.or p q))
  | .perm p q => some (Formula.imp (.or p q) (.or q p))
  | .assoc p q r => some (Formula.imp (.or p (.or q r)) (.or q (.or p r)))
  | .sum p q r => some (Formula.imp (Formula.imp q r) (Formula.imp (.or p q) (.or p r)))
  | .mp i j => optBind (lookup lines i) (fun a => optBind (lookup lines j) (fun g => mpResult a g))
  | .hyp k => lookup hyps k
  | .lem k σ prems => optBind (lookup prev k) (fun e =>
      cond (matchPrems lines prems (e.hyps.map (Formula.subst (instOf σ))))
        (some (e.goal.subst (instOf σ))) none)

/-- All lines of an entry, in order, appended to `lines`; `none` at the first wrong line. -/
def runLines (prev : List Entry) (hyps : List (Formula Nat)) :
    List (Formula Nat) → List Step → Option (List (Formula Nat))
  | lines, [] => some lines
  | lines, s :: rest => optBind (stepLine prev hyps lines s) (fun f => runLines prev hyps (lines ++ [f]) rest)

/-- The last line equals the goal (`false` for no lines). -/
def lastCheck (goal : Formula Nat) : List (Formula Nat) → Bool
  | [] => false
  | a :: l => Formula.beq (lastD a l) goal

/-- One entry, given exactly the entries before it: every line computes and the last line is the
goal. -/
def checkEntry (prev : List Entry) (e : Entry) : Bool :=
  boolOf (runLines prev e.hyps [] e.steps) (lastCheck e.goal)

/-- Each entry checked with exactly the entries before it as `prev`. -/
def checkFrom (prev : List Entry) : List Entry → Bool
  | [] => true
  | e :: rest => checkEntry prev e && checkFrom (prev ++ [e]) rest

/-- The library check. -/
def check (lib : List Entry) : Bool := checkFrom [] lib

end DerivCert
