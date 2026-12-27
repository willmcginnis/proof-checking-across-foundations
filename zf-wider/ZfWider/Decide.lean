/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.4.0. New, but for the order of the lemmas, which is that of zf-stages' Shape.lean.
-/
import ZfWider.Main

/-!
# The condition, computed

`declsShapeB ps gs os ds`: do the declarations `ds` have the wider condition, with the propositions `ps`, the families `gs` to be put on the list `one` when
their blocks have been stored, and `os` on it now? The lists are data that anyone may write: `declsShapeB_sound` turns `true` into `DeclsShape`, whatever they are.
-/

namespace ZfStages.Wider
open Fragment
open ZfStages

/-- Is the pair of a constant and a number of arguments on the list? The number is asked first: it is the cheaper question. -/
def onList (ps : List (Name × Nat)) (c : Name) (n : Nat) : Bool := ps.any fun p => n == p.2 && c == p.1

/-- The lists given as lists. -/
def Heads.of (ps os : List (Name × Nat)) : Heads := ⟨onList ps, onList os⟩

theorem Heads.addOne_of (ps os : List (Name × Nat)) (c : Name) (n : Nat) : (Heads.of ps os).addOne c n = Heads.of ps ((c, n) :: os) := by
  unfold Heads.addOne Heads.of
  congr 1
  funext c' n'
  simp only [onList, List.any_cons]
  rw [Bool.and_comm]

/-- `Shape`, computed. -/
def shapeB (H : Heads) : Expr → Bool → Bool
  | .bvar _, _ => true
  | .sort _, _ => true
  | .const _ _, _ => true
  | .app f a, _ => shapeB H f false && shapeB H a false
  | .lam A b, _ => shapeB H A true && shapeB H b false
  | .pi A B, true => shapeB H A true && shapeB H B true
  | .pi A B, false => shapeB H A false && (shapeB H B false && (oneBound H B [true] || isProp H A))
  | .letE T v b, _ => shapeB H T true && (shapeB H v false && shapeB H b false)

variable {H : Heads}

theorem shapeB_iff : ∀ (e : Expr) (t : Bool), shapeB H e t = true ↔ Shape H e t
  | .bvar _, _ => by simp [shapeB, Shape]
  | .sort _, _ => by simp [shapeB, Shape]
  | .const _ _, _ => by simp [shapeB, Shape]
  | .app f a, _ => by simp [shapeB, Shape, shapeB_iff f, shapeB_iff a]
  | .lam A b, _ => by simp [shapeB, Shape, shapeB_iff A, shapeB_iff b]
  | .pi A B, true => by simp [shapeB, Shape, shapeB_iff A, shapeB_iff B]
  | .pi A B, false => by simp [shapeB, Shape, shapeB_iff A, shapeB_iff B, or_comm]
  | .letE T v b, _ => by simp [shapeB, Shape, shapeB_iff T, shapeB_iff v, shapeB_iff b]

theorem valB_iff {e : Expr} : shapeB H e false = true ↔ Val H e := shapeB_iff e false
theorem typB_iff {e : Expr} : shapeB H e true = true ↔ Typ H e := shapeB_iff e true

/-- `CIShape`, computed. -/
def ciShapeB (H : Heads) (ci : ConstInfo) : Bool :=
  shapeB H ci.type true && match ci.kind with
    | .defn v => shapeB H v false
    | .recursor _ _ _ _ rules => rules.all fun rl => shapeB H rl.rhs false && rl.inst.isNone
    | _ => true

theorem ciShapeB_iff {ci : ConstInfo} : ciShapeB H ci = true ↔ CIShape H ci := by
  unfold ciShapeB CIShape
  rw [Bool.and_eq_true, typB_iff]
  refine and_congr Iff.rfl ?_
  cases ci.kind <;> simp [KindShape, valB_iff]

/-- `Prop`? -/
def isZeroSort : Expr → Bool
  | .sort .zero => true
  | _ => false

theorem isZeroSort_iff {e : Expr} : isZeroSort e = true ↔ e = .sort .zero := by
  cases e with
  | sort u => cases u <;> simp [isZeroSort]
  | _ => simp [isZeroSort]

/-- `NewConst`, computed from the lists. -/
def newConstB (ps os : List (Name × Nat)) (c : Name) (ci : ConstInfo) : Bool :=
  (ps.all fun p => !(c == p.1) || (p.2 == ci.type.piCount && isZeroSort ci.type.piConcl)) && os.all fun p => !(c == p.1)

theorem newConst_of {ps os : List (Name × Nat)} {c : Name} {ci : ConstInfo} (h : newConstB ps os c ci = true) : NewConst (Heads.of ps os) c ci := by
  simp only [newConstB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun n hn => ?_, fun n => ?_⟩
  · obtain ⟨p, hp, h1⟩ := List.any_eq_true.1 hn
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have := h.1 p hp
    simp only [h1.2, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, isZeroSort_iff] at this
    exact ⟨by rw [h1.1]; exact this.1.symm, this.2⟩
  · cases h2 : onList os c n with
    | false => exact h2
    | true =>
      obtain ⟨p, hp, h1⟩ := List.any_eq_true.1 h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have := h.2 p hp
      simp [h1.2] at this

/-- `FieldShape`, computed. -/
def fieldShapeB (H : Heads) (k : Nat) : Field → Bool
  | .ordinary A => shapeB H A false && (((List.range k).all fun j => !A.usesVar j) || isProp H A)
  | .reflexive tele _ => tele.isEmpty
  | .container => false

theorem fieldShapeB_iff {k : Nat} {f : Field} : fieldShapeB H k f = true ↔ FieldShape H k f := by
  cases f <;> simp [fieldShapeB, FieldShape, valB_iff]

/-- `FieldsShape`, computed. -/
def fieldsShapeB (H : Heads) : List Field → Bool
  | [] => true
  | f :: fs => fieldShapeB H fs.length f && fieldsShapeB H fs

theorem fieldsShapeB_iff : ∀ {fs : List Field}, fieldsShapeB H fs = true ↔ FieldsShape H fs
  | [] => by simp [fieldsShapeB, FieldsShape]
  | f :: fs => by simp [fieldsShapeB, FieldsShape, fieldShapeB_iff, fieldsShapeB_iff (fs := fs)]

/-- `CtxTyp`, computed. -/
def ctxTypB (H : Heads) (Γ : List Expr) : Bool := Γ.all fun A => shapeB H A true

theorem ctxTypB_iff {Γ : List Expr} : ctxTypB H Γ = true ↔ CtxTyp H Γ := by
  simp [ctxTypB, CtxTyp, typB_iff]

/-- `FieldTyp`, computed. -/
def fieldTypB (H : Heads) : Field → Bool
  | .ordinary A => shapeB H A true
  | .reflexive tele es => ctxTypB H tele && es.all fun e => shapeB H e false
  | .container => false

theorem fieldTypB_iff {f : Field} : fieldTypB H f = true ↔ FieldTyp H f := by
  cases f <;> simp [fieldTypB, FieldTyp, typB_iff, ctxTypB_iff, valB_iff]

/-- `CtorTyp`, computed. -/
def ctorTypB (H : Heads) (c : CtorSpec) : Bool := (c.fields.all fun f => fieldTypB H f) && c.idx.all fun e => shapeB H e false

theorem ctorTypB_iff {c : CtorSpec} : ctorTypB H c = true ↔ CtorTyp H c := by
  simp [ctorTypB, CtorTyp, fieldTypB_iff, valB_iff]

/-- `BlockShape`, computed. -/
def blockShapeB (H : Heads) (S : IndSpec) : Bool :=
  plainB S && (ctxTypB H S.params && (ctxTypB H S.indices && ((S.ctors.all fun c => ctorTypB H c) &&
    (decide (S.sort = .zero) || S.ctors.all fun c => fieldsShapeB H c.fields))))

theorem blockShapeB_iff {S : IndSpec} : blockShapeB H S = true ↔ BlockShape H S := by
  simp [blockShapeB, BlockShape, plainB_iff, ctxTypB_iff, ctorTypB_iff, fieldsShapeB_iff]

/-- `IsProofField`, computed. -/
def isProofFieldB (H : Heads) (S : IndSpec) (k : Nat) : Field → Bool
  | .ordinary A => isProp H A || isPropParam S k A
  | _ => false

/-- `ProofFields`, computed. -/
def proofFieldsB (H : Heads) (S : IndSpec) : List Field → Bool
  | [] => true
  | f :: fs => isProofFieldB H S fs.length f && proofFieldsB H S fs

theorem proofFieldsB_iff {S : IndSpec} : ∀ {fs : List Field}, proofFieldsB H S fs = true ↔ ProofFields H S fs
  | [] => by simp [proofFieldsB, ProofFields]
  | f :: fs => by
    rw [proofFieldsB, ProofFields, Bool.and_eq_true, proofFieldsB_iff]
    refine and_congr ?_ Iff.rfl
    cases f <;> simp [isProofFieldB, IsProofField]

/-- `DeclShape`, computed from the lists. -/
def declShapeB (ps os : List (Name × Nat)) (d : Decl) : Bool :=
  let H := Heads.of ps os
  match d with
  | .defn c ci => ciShapeB H ci && newConstB ps os c ci
  | .thm c ci v => (ciShapeB H ci && newConstB ps os c ci) && shapeB H v false
  | .ind S => blockShapeB H S && ((ciShapeB H S.indInfo && newConstB ps os S.name S.indInfo) &&
      ((S.ctors.all fun c => ciShapeB H (S.ctorInfo c) && newConstB ps os c.name (S.ctorInfo c)) &&
        (ciShapeB H S.recInfo && newConstB ps os S.recName S.recInfo)))
  | .hole _ _ _ => false

theorem declShapeB_sound {ps os : List (Name × Nat)} {d : Decl} (h : declShapeB ps os d = true) : DeclShape (Heads.of ps os) d := by
  cases d with
  | defn c ci =>
    simp only [declShapeB, Bool.and_eq_true] at h
    exact ⟨ciShapeB_iff.1 h.1, newConst_of h.2⟩
  | thm c ci v =>
    simp only [declShapeB, Bool.and_eq_true] at h
    exact ⟨⟨ciShapeB_iff.1 h.1.1, newConst_of h.1.2⟩, valB_iff.1 h.2⟩
  | hole _ _ _ => cases h
  | ind S =>
    simp only [declShapeB, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨blockShapeB_iff.1 h.1, ⟨ciShapeB_iff.1 h.2.1.1, newConst_of h.2.1.2⟩,
      fun c hc => ⟨ciShapeB_iff.1 (h.2.2.1 c hc).1, newConst_of (h.2.2.1 c hc).2⟩, ciShapeB_iff.1 h.2.2.2.1, newConst_of h.2.2.2.2⟩

/-- Is this a block whose family is to go on the list, and may it? -/
def growB (ps : List (Name × Nat)) (gs : List Name) (os : List (Name × Nat)) : Decl → Option (Name × Nat)
  | .ind S => if (gs.any fun g => g == S.name) && S.ctors.all fun c => proofFieldsB (Heads.of ps os) S c.fields then some (S.name, S.nP + S.nI) else none
  | _ => none

/-- **The condition on a file, computed.** -/
def declsShapeB (ps : List (Name × Nat)) (gs : List Name) : List (Name × Nat) → List Decl → Bool
  | _, [] => true
  | os, d :: ds => declShapeB ps os d && match growB ps gs os d with
    | some p => declsShapeB ps gs (p :: os) ds
    | none => declsShapeB ps gs os ds

/-- The families on the list `one` at the end of the file. -/
def endFamilies (ps : List (Name × Nat)) (gs : List Name) : List (Name × Nat) → List Decl → List (Name × Nat)
  | os, [] => os
  | os, d :: ds => match growB ps gs os d with
    | some p => endFamilies ps gs (p :: os) ds
    | none => endFamilies ps gs os ds

/-- **A `true` is the condition**, whatever the lists. A wrong one cannot make a `true` that is false: an entry about a constant that the file stores is checked, one
about a name that it does not store says nothing, and a family that may not go on the list `one` stays off it. -/
theorem declsShapeB_sound {ps : List (Name × Nat)} {gs : List Name} : ∀ {ds : List Decl} {os : List (Name × Nat)},
    declsShapeB ps gs os ds = true → DeclsShape (Heads.of ps os) ds (Heads.of ps (endFamilies ps gs os ds))
  | [], _, _ => .nil
  | d :: ds, os, h => by
    rw [declsShapeB, Bool.and_eq_true] at h
    have hd := declShapeB_sound h.1
    have h2 := h.2
    rw [endFamilies]
    split at h2
    · rename_i p hp
      cases d with
      | ind S =>
        rw [growB] at hp
        split at hp
        · rename_i hc
          cases hp
          rw [Bool.and_eq_true, List.all_eq_true] at hc
          refine .grow hd (fun c hc' => proofFieldsB_iff.1 (hc.2 c hc')) ?_
          rw [Heads.addOne_of]
          exact declsShapeB_sound h2
        · cases hp
      | _ => cases hp
    · exact .cons hd (declsShapeB_sound h2)

end ZfStages.Wider
