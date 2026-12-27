/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.19.0 (2026-12-26). New: is a term a proof? A guess, which decides only what is tried first.
-/
import ProvedCore.Env

/-!
# Is this term a proof?

Two proofs of one proposition are equal, whatever they are (`DefEq.proofIrrel`), so a comparison of proofs need not unfold them. Until 0.18.0 the core asked that last, when nothing else had shown two terms equal, and not at all where only a `yes`
is of use: such comparisons could unfold proofs repeatedly. Lean's kernel, con-leche and nanoda ask it early. To ask it the rule needs the type of both sides and its sort, which is work, and wasted on the
many terms that are no proofs. con-leche looks at the head of a term first (`notProofFast`, ConLeche/Kernel/PropRead.lean); this file is the same idea.

`guess` says of a term what the type at the end of its head's stored type says: that it is a proof, that it is none, or that it does not know. **Nothing is derived from it**: a wrong guess costs time, or leaves the question for later, as before.
It looks at the head's type, whose end each stored constant keeps (`Entry.out`), and at an argument only where that end is a variable; no reduction, and `guessSteps` limits the recursive guesses. Beside the answer comes an estimate of what was gone through, which the caller charges (`guessed`, Typing.lean); the spine of `Entry.out` on the way to its head, for one, is not in it.
-/

namespace ProvedCore

open Fragment

/-- What a guess says. -/
inductive Guess where
  | proof
  | data
  | open_
  deriving DecidableEq, Inhabited

/-- Is a level 0 at all values, above 0 at all, or neither, as far as its first nodes tell? `σ` says it of the parameters. (Of a sort: whether its types are propositions.) -/
def guessLevel (σ : Name → Guess) : Nat → Level → Guess
  | 0, _ => .open_
  | _ + 1, .zero => .proof
  | _ + 1, .succ _ => .data
  | n + 1, .max a b => match guessLevel σ n a, guessLevel σ n b with
    | .data, _ | _, .data => .data
    | .proof, .proof => .proof
    | _, _ => .open_
  | n + 1, .imax _ b => match guessLevel σ n b with
    | .data => .data
    | .proof => .proof
    | .open_ => .open_
  | _ + 1, .param p => σ p

/-- The parameters `ps` at the levels `ls`. -/
def guessParams (σ : Name → Guess) : List Name → List Lev → Name → Guess
  | p :: ps, l :: ls, q => if p = q then guessLevel σ 8 l.l else guessParams σ ps ls q
  | _, _, _ => .open_

/-- How far a guess goes. -/
def guessSteps : Nat := 12

/-- The entry `i` of a spine, as the spine's head sees its arguments: number `i` from the first. -/
def Tm.argAt (e : Tm) (i : Nat) : Option Tm := go e e.nArgs
where
  go : Tm → Nat → Option Tm
    | .app f a, n + 1 => if n = i then some a else go f n
    | _, _ => none

mutual

/-- The things in the type `T` (or in the types that the function `T` gives): are they proofs? `σ`: of the level parameters in `T`. `Γ`: the types of the variables, if they are known. This one and `guess` also
add an estimate of what they go through besides their steps onto `w`. -/
def guessIn (env : PEnv) (σ : Name → Guess) (Γ : Option Ctx) : Nat → Tm → Nat → Guess × Nat
  | 0, _, w => (.open_, w)
  | n + 1, T, w => match T with
    | .pi A B => guessIn env σ (Γ.map (.cons A)) n B w
    | .lam A B => guessIn env σ (Γ.map (.cons A)) n B w
    | .sort _ => (.data, w)
    | .letE .. => (.open_, w)
    | T =>
      let k := T.nArgs
      let w := w + k
      match T.head with
      | .const c ls =>
        let w := w + ls.length
        match env.role? c with
        | some e =>
          if k > e.pis then (.open_, w) else match e.out with
            | .sort u => (guessLevel (guessParams σ e.info.lparams ls) 8 u.l, w)
            | _ => (.open_, w)
        | none => (.open_, w)
      | .bvar i => match Γ with
        | some Γ =>
          let w := w + i / 64
          match Γ.get? i with
          | some ⟨A, _⟩ => (guessSort σ n A, w)
          | none => (.open_, w)
        | none => (.open_, w)
      | .lam A B => guessIn env σ (Γ.map (.cons A)) n B w
      | _ => (.open_, w)

/-- `A` ends in a sort: are the things in the types that it speaks of proofs? -/
def guessSort (σ : Name → Guess) : Nat → Tm → Guess
  | 0, _ => .open_
  | n + 1, .pi _ B => guessSort σ n B
  | _ + 1, .sort u => guessLevel σ 8 u.l
  | _ + 1, _ => .open_

end

/-- Does a type, or a function to types, end in a sort? -/
def endsInSort : Nat → Tm → Bool
  | _, .sort _ => true
  | n + 1, .pi _ B => endsInSort n B
  | n + 1, .lam _ B => endsInSort n B
  | _, _ => false

/-- Is `e` a proof? -/
def guess (env : PEnv) : Nat → Ctx → Tm → Nat → Guess × Nat
  | 0, _, _, w => (.open_, w)
  | n + 1, Γ, e, w => match e with
    | .sort _ | .pi .. => (.data, w)
    | .lam A b => guess env n (.cons A Γ) b w
    | .letE .. => (.open_, w)
    | e =>
      let k := e.nArgs
      let w := w + k
      match e.head with
      | .const c ls =>
        let w := w + ls.length
        match env.role? c with
        | some en =>
          match en.out.head with
          | .sort _ => (if k > en.pis then .open_ else .data, w)
          | .bvar i =>
            -- the type is one of the arguments, or what it gives (a recursor's motive, say)
            match if i < en.pis then e.argAt (en.pis - 1 - i) else none with
            | some P =>
              let (g, w) := guessIn env (fun _ => .open_) (some Γ) guessSteps P w
              -- with more arguments than the type has binders, `P` gives functions: what these give is a proof when they are, and else is known only when it is a type
              (if k > en.pis && g = .data && !endsInSort guessSteps P then .open_ else g, w)
            | none => (.open_, w)
          | _ => if k > en.pis then (.open_, w) else guessIn env (guessParams (fun _ => .open_) en.info.lparams ls) none guessSteps en.out w
        | none => (.open_, w)
      | .bvar i =>
        let w := w + i / 64
        match Γ.get? i with
        | some ⟨A, _⟩ =>
          let p := A.pisOf
          if k > p then (.open_, w + p) else guessIn env (fun _ => .open_) none guessSteps A (w + p)
        | none => (.open_, w)
      | .lam A b => let (Γ, b) := body (k - 1) (.cons A Γ) b; guess env n Γ b w
      | _ => (.open_, w)
where
  /-- A λ's body past the binders that have arguments, and its context. -/
  body : Nat → Ctx → Tm → Ctx × Tm
    | k + 1, Γ, .lam A b => body k (.cons A Γ) b
    | _, Γ, b => (Γ, b)

end ProvedCore
