/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29).
-/
import ProvedCore.LevelSound

/-!
# What the core uses of the level procedure

The facts the core's derivations need, read off `LevelSound.lean`:
a `true` of our `eq` is the oracle premise `LevelOracle.eq u v = true`
of `DefEq.sort`, `DefEq.proofIrrel` and `ThmOk`, at every oracle; a
`true` of our `le` is the premise `LevelOracle.le u v = true` of the
block checks and `Red.iotaStrict`; a `true` of our `eqList` is
`Level.eqList` of `DefEq.const`.
-/

namespace ProvedCore.LevelFacts

open Fragment

theorem oracle_eq [LevelOracle] {a b : Level} (h : ProvedCore.Level.eq a b = true) :
    LevelOracle.eq a b = true :=
  ProvedCore.Level.oracle_eq h

/-- A `true` of our `le` is the oracle premise `LevelOracle.le a b = true`
(`IndSpec.FieldBound`, `NeverProp`, `Red.iotaStrict`), at every oracle:
`le_sound` with `LevelOracle.le_iff` (`Level.lean`). -/
theorem oracle_le [LevelOracle] {a b : Level} (h : ProvedCore.Level.le a b = true) :
    LevelOracle.le a b = true :=
  ProvedCore.Level.oracle_le h

theorem eqList_oracle [LevelOracle] {as bs : List Level} (h : ProvedCore.Level.eqList as bs = true) :
    Fragment.Level.eqList as bs = true :=
  ProvedCore.Level.eqList_oracle h

/-! ## The capped comparisons: a `some true` (or a capped `true`) is our `true` -/

theorem leD_sound {a b : Level} (h : ProvedCore.Level.leD a b = some true) :
    ProvedCore.Level.le a b = true := by
  unfold ProvedCore.Level.leD at h
  split at h
  · cases h
  · exact Option.some.inj h

theorem eqD_sound {a b : Level} (h : ProvedCore.Level.eqD a b = some true) :
    ProvedCore.Level.eq a b = true := by
  cases hab : ProvedCore.Level.leD a b with
  | none => simp [ProvedCore.Level.eqD, hab] at h
  | some x =>
    cases x with
    | false => simp [ProvedCore.Level.eqD, hab] at h
    | true =>
      have hba : ProvedCore.Level.leD b a = some true := by
        simpa [ProvedCore.Level.eqD, hab] using h
      simp [ProvedCore.Level.eq, leD_sound hab, leD_sound hba]

theorem eqListD_sound : ∀ {as bs : List Level}, ProvedCore.Level.eqListD as bs = some true →
    ProvedCore.Level.eqList as bs = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ProvedCore.Level.eqListD] at h
  | _ :: _, [], h => by simp [ProvedCore.Level.eqListD] at h
  | a :: as, b :: bs, h => by
    cases hab : ProvedCore.Level.eqD a b with
    | none =>
      cases hr : ProvedCore.Level.eqListD as bs with
      | none => simp [ProvedCore.Level.eqListD, hab, hr] at h
      | some x => cases x <;> simp [ProvedCore.Level.eqListD, hab, hr] at h
    | some x =>
      cases x with
      | false => simp [ProvedCore.Level.eqListD, hab] at h
      | true =>
        have h' : ProvedCore.Level.eqListD as bs = some true := by
          simpa [ProvedCore.Level.eqListD, hab] using h
        simp [ProvedCore.Level.eqList, eqD_sound hab, eqListD_sound h']

theorem leC_sound {a b : Level} (h : ProvedCore.Level.leC a b = true) :
    ProvedCore.Level.le a b = true := by
  cases hd : ProvedCore.Level.leD a b with
  | none => simp [ProvedCore.Level.leC, hd] at h
  | some x =>
    cases x with
    | false => simp [ProvedCore.Level.leC, hd] at h
    | true => exact leD_sound hd

theorem eqC_sound {a b : Level} (h : ProvedCore.Level.eqC a b = true) :
    ProvedCore.Level.eq a b = true := by
  cases hd : ProvedCore.Level.eqD a b with
  | none => simp [ProvedCore.Level.eqC, hd] at h
  | some x =>
    cases x with
    | false => simp [ProvedCore.Level.eqC, hd] at h
    | true => exact eqD_sound hd

theorem eqListC_sound {as bs : List Level} (h : ProvedCore.Level.eqListC as bs = true) :
    ProvedCore.Level.eqList as bs = true := by
  cases hd : ProvedCore.Level.eqListD as bs with
  | none => simp [ProvedCore.Level.eqListC, hd] at h
  | some x =>
    cases x with
    | false => simp [ProvedCore.Level.eqListC, hd] at h
    | true => exact eqListD_sound hd

end ProvedCore.LevelFacts
