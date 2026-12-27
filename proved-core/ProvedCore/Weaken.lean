/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: one line for each rule of con-leche's whitepaper/Fragment/Rules.lean at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche.)
Part of proved-core 0.15.0 (2026-12-24). Made by a generator of this project, not published, out of bounded-fragment/BoundedFragment/Eta/Rules.lean: do not edit. First in 0.8.0 (2026-12-22): a derivation holds in a longer context.
-/
import ProvedCore.Switch.Rules

/-!
# More variables outside

Contexts are innermost first, so more outer variables are more entries at the end, and no index changes. Every rule reads the context at one place only, a variable's type (`Infer.bvar`). So each judgement keeps holding
when entries are put at the end. The core uses it where a question is asked and kept in the first entries of its context, as far as the term can reach (`Ctx.reach`, `Typing.lean`). Since 0.19.0 it asks in a smaller part where it can (Thin.lean, by RenameRules.lean).
-/

namespace ProvedCore.Weaken

open Fragment (Env Expr LevelOracle)
open Sw

variable [Switch] [LevelOracle] {env : Env} {Δ : List Expr}

omit [Switch] [LevelOracle] in
theorem get_append {Γ : List Expr} {i : Nat} {A : Expr} (h : Γ[i]? = some A) : (Γ ++ Δ)[i]? = some A := by
  have hl : i < Γ.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hl]
  exact h

mutual

theorem red_append {Γ : List Expr} {a b : Expr} : Red env Γ a b → Red env (Γ ++ Δ) a b
  | .refl => .refl
  | .trans h1 h2 => .trans (red_append h1) (red_append h2)
  | .appFn h1 => .appFn (red_append h1)
  | .beta => .beta
  | .zeta => .zeta
  | .delta h1 h2 h3 => .delta h1 h2 h3
  | .iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 => .iota h1 h2 h3 h4 h5 (red_append h6) h7 h8 h9 h10 h11 h12
      h13 h14 h15 (infer_append h16) (defEq_append h17) h18 h19 (fun p hp => infer_append (h20 p hp)) (fun p hp => defEq_append (h21 p hp)) h22 (fun p hp => defEq_append
      (h23 p hp)) h24 h25 h26 (fun p hp => defEq_append (h27 p hp))
  | .iotaProp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 => .iotaProp h1 h2 h3 h4 h5 (red_append h6)
      h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 (fun p hp => infer_append (h18 p hp)) (fun p hp => defEq_append (h19 p hp)) h20 (fun p hp => defEq_append (h21 p hp)) h22
      h23 h24 (fun p hp => defEq_append (h25 p hp)) h26 h27 h28 h29 h30
  | .iotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 => .iotaNested h1 h2 h3 h4 h5 (red_append h6)
      h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 (infer_append h17) (defEq_append h18) h19 h20 (fun p hp => infer_append (h21 p hp)) (fun p hp => defEq_append (h22 p hp)) h23
      h24 (fun p hp => defEq_append (h25 p hp)) h26 h27 h28 (fun p hp => defEq_append (h29 p hp))
  | .iotaSlot h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 => .iotaSlot h1 h2 h3 h4 h5 (red_append h6) h7 h8 h9 h10 h11 h12
      h13 h14 h15 h16 h17 (fun p hp => infer_append (h18 p hp)) (fun p hp => defEq_append (h19 p hp)) h20 (fun p hp => defEq_append (h21 p hp)) h22 h23 h24 (fun p hp =>
      defEq_append (h25 p hp))
  | .iotaNestedSlot h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 => .iotaNestedSlot h1 h2 h3 h4 h5 (red_append h6)
      h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 (fun p hp => infer_append (h19 p hp)) (fun p hp => defEq_append (h20 p hp)) h21 h22 (fun p hp => defEq_append (h23 p
      hp)) h24 h25 h26 (fun p hp => defEq_append (h27 p hp))
  | .iotaStrict h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 => .iotaStrict h1 h2 h3 h4 h5 (red_append h6) h7 h8
      h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 (fun p hp => defEq_append (h24 p hp)) h25 h26 h27 (fun p hp => defEq_append (h28 p hp))
  | .iotaNestedStrict h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 => .iotaNestedStrict h1 h2 h3 h4 h5
      (red_append h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 (fun p hp => defEq_append (h26 p hp)) h27 h28 h29 (fun p hp => defEq_append
      (h30 p hp))
  | .iotaK h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => .iotaK h1 h2 h3 h4 h5 h6 h7 (infer_append h8) (red_append h9) (infer_append h10) (defEq_append h11)
  | .etaStruct h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => .etaStruct h1 h2 h3 h4 h5 h6 h7 h8 h9 (infer_append h10) (red_append h11) h12 (fun p hp => infer_append
      (h13 p hp)) (fun p hp => red_append (h14 p hp))

theorem defEq_append {Γ : List Expr} {a b : Expr} : DefEq env Γ a b → DefEq env (Γ ++ Δ) a b
  | .refl => .refl
  | .symm h1 => .symm (defEq_append h1)
  | .redL h1 h2 => .redL (red_append h1) (defEq_append h2)
  | .sort h1 => .sort h1
  | .const h1 => .const h1
  | .pi h1 h2 => .pi (defEq_append h1) (defEq_append h2)
  | .lam h1 h2 h3 h4 h5 => .lam (defEq_append h1) (defEq_append h2) (infer_append h3) (infer_append h4) (defEq_append h5)
  | .lamProp h1 h2 h3 h4 h5 => .lamProp (defEq_append h1) (defEq_append h2) (infer_append h3) (red_append h4) h5
  | .lamConst h1 h2 h3 h4 => .lamConst (defEq_append h1) (defEq_append h2) h3 h4
  | .etaProp h1 h2 h3 h4 h5 h6 h7 => .etaProp (infer_append h1) (red_append h2) (defEq_append h3) (defEq_append h4) (infer_append h5) (red_append h6) h7
  | .appIn h1 h2 h3 h4 => .appIn (defEq_append h1) (infer_append h2) (red_append h3) (defEqIn_append h4)
  | .app h1 h2 => .app (defEq_append h1) (defEq_append h2)
  | .eta h1 h2 h3 h4 h5 h6 => .eta (infer_append h1) (red_append h2) (defEq_append h3) (defEq_append h4) (infer_append h5) (defEq_append h6)
  | .proofIrrel h1 h2 h3 h4 h5 h6 h7 h8 => .proofIrrel (infer_append h1) (infer_append h2) (red_append h3) h4 (infer_append h5) (infer_append h6) (red_append h7) h8
  | .lams h1 => .lams (defEqLams_append h1)

theorem defEqLams_append {Γ : List Expr} {a b : Expr} : DefEqLams env Γ a b → DefEqLams env (Γ ++ Δ) a b
  | .refl => .refl
  | .inner h1 h2 h3 h4 h5 => .inner (defEq_append h1) (defEq_append h2) (infer_append h3) (infer_append h4) (defEq_append h5)
  | .outer h1 h2 => .outer (defEq_append h1) (defEqLams_append h2)

theorem defEqIn_append {Γ : List Expr} {a b c : Expr} : DefEqIn env Γ a b c → DefEqIn env (Γ ++ Δ) a b c
  | .of h1 => .of (defEq_append h1)
  | .symm h1 => .symm (defEqIn_append h1)
  | .lam h1 h2 => .lam (red_append h1) (defEqIn_append h2)
  | .eta h1 h2 => .eta (red_append h1) (defEqIn_append h2)

theorem infer_append {Γ : List Expr} {a b : Expr} : Infer env Γ a b → Infer env (Γ ++ Δ) a b
  | .bvar h1 => .bvar (get_append h1)
  | .sort => .sort
  | .const h1 h2 => .const h1 h2
  | .pi h1 h2 h3 h4 => .pi (infer_append h1) (red_append h2) (infer_append h3) (red_append h4)
  | .lam h1 h2 h3 => .lam (infer_append h1) (red_append h2) (infer_append h3)
  | .app h1 h2 h3 h4 => .app (infer_append h1) (red_append h2) (infer_append h3) (defEq_append h4)
  | .letE h1 h2 h3 h4 h5 => .letE (infer_append h1) (red_append h2) (infer_append h3) (defEq_append h4) (infer_append h5)

end

end ProvedCore.Weaken
