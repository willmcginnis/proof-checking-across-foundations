/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: one line for each rule of con-leche's whitepaper/Fragment/Rules.lean at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche.)
Part of proved-core 0.15.0 (2026-12-24). Made by a generator of this project, not published, out of bounded-fragment/BoundedFragment/Eta/Rules.lean: do not edit.
-/
import ProvedCore.Switch.Rules

/-!
# The switched rules between con-leche's and those with structure eta

* `red_of_fragment` … `infer_of_fragment`: what con-leche's rules derive, the switched ones derive, on or off;
* `red_to_fragment` … `infer_to_fragment`: **switched off, they are con-leche's**: the added rule asks that the switch is on;
* `red_to_eta` … `infer_to_eta`: they are contained in the rules with structure eta, on or off.
-/

namespace ProvedCore.Sw

open Fragment (Env Expr LevelOracle)

variable [Switch] [LevelOracle] {env : Env}

mutual

theorem red_of_fragment {Γ : List Expr} {a b : Expr} : Fragment.Red env Γ a b → Red env Γ a b
  | .refl => .refl
  | .trans h1 h2 => .trans (red_of_fragment h1) (red_of_fragment h2)
  | .appFn h1 => .appFn (red_of_fragment h1)
  | .beta => .beta
  | .zeta => .zeta
  | .delta h1 h2 h3 => .delta h1 h2 h3
  | .iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 => .iota h1 h2 h3 h4 h5 (red_of_fragment h6) h7 h8 h9 h10 h11
      h12 h13 h14 h15 (infer_of_fragment h16) (defEq_of_fragment h17) h18 h19 (fun p hp => infer_of_fragment (h20 p hp)) (fun p hp => defEq_of_fragment (h21 p hp)) h22
      (fun p hp => defEq_of_fragment (h23 p hp)) h24 h25 h26 (fun p hp => defEq_of_fragment (h27 p hp))
  | .iotaProp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 => .iotaProp h1 h2 h3 h4 h5 (red_of_fragment
      h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 (fun p hp => infer_of_fragment (h18 p hp)) (fun p hp => defEq_of_fragment (h19 p hp)) h20 (fun p hp =>
      defEq_of_fragment (h21 p hp)) h22 h23 h24 (fun p hp => defEq_of_fragment (h25 p hp)) h26 h27 h28 h29 h30
  | .iotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 => .iotaNested h1 h2 h3 h4 h5 (red_of_fragment
      h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 (infer_of_fragment h17) (defEq_of_fragment h18) h19 h20 (fun p hp => infer_of_fragment (h21 p hp)) (fun p hp =>
      defEq_of_fragment (h22 p hp)) h23 h24 (fun p hp => defEq_of_fragment (h25 p hp)) h26 h27 h28 (fun p hp => defEq_of_fragment (h29 p hp))
  | .iotaSlot h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 => .iotaSlot h1 h2 h3 h4 h5 (red_of_fragment h6) h7 h8 h9 h10 h11
      h12 h13 h14 h15 h16 h17 (fun p hp => infer_of_fragment (h18 p hp)) (fun p hp => defEq_of_fragment (h19 p hp)) h20 (fun p hp => defEq_of_fragment (h21 p hp)) h22 h23
      h24 (fun p hp => defEq_of_fragment (h25 p hp))
  | .iotaNestedSlot h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 => .iotaNestedSlot h1 h2 h3 h4 h5 (red_of_fragment
      h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 (fun p hp => infer_of_fragment (h19 p hp)) (fun p hp => defEq_of_fragment (h20 p hp)) h21 h22 (fun p hp =>
      defEq_of_fragment (h23 p hp)) h24 h25 h26 (fun p hp => defEq_of_fragment (h27 p hp))
  | .iotaStrict h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 => .iotaStrict h1 h2 h3 h4 h5 (red_of_fragment h6)
      h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 (fun p hp => defEq_of_fragment (h24 p hp)) h25 h26 h27 (fun p hp => defEq_of_fragment (h28 p hp))
  | .iotaNestedStrict h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 => .iotaNestedStrict h1 h2 h3 h4 h5
      (red_of_fragment h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 (fun p hp => defEq_of_fragment (h26 p hp)) h27 h28 h29 (fun p hp =>
      defEq_of_fragment (h30 p hp))
  | .iotaK h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => .iotaK h1 h2 h3 h4 h5 h6 h7 (infer_of_fragment h8) (red_of_fragment h9) (infer_of_fragment h10) (defEq_of_fragment h11)

theorem defEq_of_fragment {Γ : List Expr} {a b : Expr} : Fragment.DefEq env Γ a b → DefEq env Γ a b
  | .refl => .refl
  | .symm h1 => .symm (defEq_of_fragment h1)
  | .redL h1 h2 => .redL (red_of_fragment h1) (defEq_of_fragment h2)
  | .sort h1 => .sort h1
  | .const h1 => .const h1
  | .pi h1 h2 => .pi (defEq_of_fragment h1) (defEq_of_fragment h2)
  | .lam h1 h2 h3 h4 h5 => .lam (defEq_of_fragment h1) (defEq_of_fragment h2) (infer_of_fragment h3) (infer_of_fragment h4) (defEq_of_fragment h5)
  | .lamProp h1 h2 h3 h4 h5 => .lamProp (defEq_of_fragment h1) (defEq_of_fragment h2) (infer_of_fragment h3) (red_of_fragment h4) h5
  | .lamConst h1 h2 h3 h4 => .lamConst (defEq_of_fragment h1) (defEq_of_fragment h2) h3 h4
  | .etaProp h1 h2 h3 h4 h5 h6 h7 => .etaProp (infer_of_fragment h1) (red_of_fragment h2) (defEq_of_fragment h3) (defEq_of_fragment h4) (infer_of_fragment h5)
      (red_of_fragment h6) h7
  | .appIn h1 h2 h3 h4 => .appIn (defEq_of_fragment h1) (infer_of_fragment h2) (red_of_fragment h3) (defEqIn_of_fragment h4)
  | .app h1 h2 => .app (defEq_of_fragment h1) (defEq_of_fragment h2)
  | .eta h1 h2 h3 h4 h5 h6 => .eta (infer_of_fragment h1) (red_of_fragment h2) (defEq_of_fragment h3) (defEq_of_fragment h4) (infer_of_fragment h5) (defEq_of_fragment h6)
  | .proofIrrel h1 h2 h3 h4 h5 h6 h7 h8 => .proofIrrel (infer_of_fragment h1) (infer_of_fragment h2) (red_of_fragment h3) h4 (infer_of_fragment h5) (infer_of_fragment h6)
      (red_of_fragment h7) h8
  | .lams h1 => .lams (defEqLams_of_fragment h1)

theorem defEqLams_of_fragment {Γ : List Expr} {a b : Expr} : Fragment.DefEqLams env Γ a b → DefEqLams env Γ a b
  | .refl => .refl
  | .inner h1 h2 h3 h4 h5 => .inner (defEq_of_fragment h1) (defEq_of_fragment h2) (infer_of_fragment h3) (infer_of_fragment h4) (defEq_of_fragment h5)
  | .outer h1 h2 => .outer (defEq_of_fragment h1) (defEqLams_of_fragment h2)

theorem defEqIn_of_fragment {Γ : List Expr} {a b c : Expr} : Fragment.DefEqIn env Γ a b c → DefEqIn env Γ a b c
  | .of h1 => .of (defEq_of_fragment h1)
  | .symm h1 => .symm (defEqIn_of_fragment h1)
  | .lam h1 h2 => .lam (red_of_fragment h1) (defEqIn_of_fragment h2)
  | .eta h1 h2 => .eta (red_of_fragment h1) (defEqIn_of_fragment h2)

theorem infer_of_fragment {Γ : List Expr} {a b : Expr} : Fragment.Infer env Γ a b → Infer env Γ a b
  | .bvar h1 => .bvar h1
  | .sort => .sort
  | .const h1 h2 => .const h1 h2
  | .pi h1 h2 h3 h4 => .pi (infer_of_fragment h1) (red_of_fragment h2) (infer_of_fragment h3) (red_of_fragment h4)
  | .lam h1 h2 h3 => .lam (infer_of_fragment h1) (red_of_fragment h2) (infer_of_fragment h3)
  | .app h1 h2 h3 h4 => .app (infer_of_fragment h1) (red_of_fragment h2) (infer_of_fragment h3) (defEq_of_fragment h4)
  | .letE h1 h2 h3 h4 h5 => .letE (infer_of_fragment h1) (red_of_fragment h2) (infer_of_fragment h3) (defEq_of_fragment h4) (infer_of_fragment h5)
end

mutual

theorem red_to_fragment (off : Switch.on = false) {Γ : List Expr} {a b : Expr} : Red env Γ a b → Fragment.Red env Γ a b
  | .refl => .refl
  | .trans h1 h2 => .trans (red_to_fragment off h1) (red_to_fragment off h2)
  | .appFn h1 => .appFn (red_to_fragment off h1)
  | .beta => .beta
  | .zeta => .zeta
  | .delta h1 h2 h3 => .delta h1 h2 h3
  | .iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 => .iota h1 h2 h3 h4 h5 (red_to_fragment off h6) h7 h8 h9 h10
      h11 h12 h13 h14 h15 (infer_to_fragment off h16) (defEq_to_fragment off h17) h18 h19 (fun p hp => infer_to_fragment off (h20 p hp)) (fun p hp => defEq_to_fragment
      off (h21 p hp)) h22 (fun p hp => defEq_to_fragment off (h23 p hp)) h24 h25 h26 (fun p hp => defEq_to_fragment off (h27 p hp))
  | .iotaProp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 => .iotaProp h1 h2 h3 h4 h5 (red_to_fragment
      off h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 (fun p hp => infer_to_fragment off (h18 p hp)) (fun p hp => defEq_to_fragment off (h19 p hp)) h20 (fun p hp =>
      defEq_to_fragment off (h21 p hp)) h22 h23 h24 (fun p hp => defEq_to_fragment off (h25 p hp)) h26 h27 h28 h29 h30
  | .iotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 => .iotaNested h1 h2 h3 h4 h5 (red_to_fragment
      off h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 (infer_to_fragment off h17) (defEq_to_fragment off h18) h19 h20 (fun p hp => infer_to_fragment off (h21 p hp)) (fun p
      hp => defEq_to_fragment off (h22 p hp)) h23 h24 (fun p hp => defEq_to_fragment off (h25 p hp)) h26 h27 h28 (fun p hp => defEq_to_fragment off (h29 p hp))
  | .iotaSlot h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 => .iotaSlot h1 h2 h3 h4 h5 (red_to_fragment off h6) h7 h8 h9 h10
      h11 h12 h13 h14 h15 h16 h17 (fun p hp => infer_to_fragment off (h18 p hp)) (fun p hp => defEq_to_fragment off (h19 p hp)) h20 (fun p hp => defEq_to_fragment off
      (h21 p hp)) h22 h23 h24 (fun p hp => defEq_to_fragment off (h25 p hp))
  | .iotaNestedSlot h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 => .iotaNestedSlot h1 h2 h3 h4 h5 (red_to_fragment
      off h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 (fun p hp => infer_to_fragment off (h19 p hp)) (fun p hp => defEq_to_fragment off (h20 p hp)) h21 h22 (fun p hp
      => defEq_to_fragment off (h23 p hp)) h24 h25 h26 (fun p hp => defEq_to_fragment off (h27 p hp))
  | .iotaStrict h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 => .iotaStrict h1 h2 h3 h4 h5 (red_to_fragment off
      h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 (fun p hp => defEq_to_fragment off (h24 p hp)) h25 h26 h27 (fun p hp => defEq_to_fragment off
      (h28 p hp))
  | .iotaNestedStrict h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 => .iotaNestedStrict h1 h2 h3 h4 h5
      (red_to_fragment off h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 (fun p hp => defEq_to_fragment off (h26 p hp)) h27 h28 h29 (fun p
      hp => defEq_to_fragment off (h30 p hp))
  | .iotaK h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => .iotaK h1 h2 h3 h4 h5 h6 h7 (infer_to_fragment off h8) (red_to_fragment off h9) (infer_to_fragment off h10)
      (defEq_to_fragment off h11)
  | .etaStruct h1 .. => nomatch h1.symm.trans off

theorem defEq_to_fragment (off : Switch.on = false) {Γ : List Expr} {a b : Expr} : DefEq env Γ a b → Fragment.DefEq env Γ a b
  | .refl => .refl
  | .symm h1 => .symm (defEq_to_fragment off h1)
  | .redL h1 h2 => .redL (red_to_fragment off h1) (defEq_to_fragment off h2)
  | .sort h1 => .sort h1
  | .const h1 => .const h1
  | .pi h1 h2 => .pi (defEq_to_fragment off h1) (defEq_to_fragment off h2)
  | .lam h1 h2 h3 h4 h5 => .lam (defEq_to_fragment off h1) (defEq_to_fragment off h2) (infer_to_fragment off h3) (infer_to_fragment off h4) (defEq_to_fragment off h5)
  | .lamProp h1 h2 h3 h4 h5 => .lamProp (defEq_to_fragment off h1) (defEq_to_fragment off h2) (infer_to_fragment off h3) (red_to_fragment off h4) h5
  | .lamConst h1 h2 h3 h4 => .lamConst (defEq_to_fragment off h1) (defEq_to_fragment off h2) h3 h4
  | .etaProp h1 h2 h3 h4 h5 h6 h7 => .etaProp (infer_to_fragment off h1) (red_to_fragment off h2) (defEq_to_fragment off h3) (defEq_to_fragment off h4) (infer_to_fragment
      off h5) (red_to_fragment off h6) h7
  | .appIn h1 h2 h3 h4 => .appIn (defEq_to_fragment off h1) (infer_to_fragment off h2) (red_to_fragment off h3) (defEqIn_to_fragment off h4)
  | .app h1 h2 => .app (defEq_to_fragment off h1) (defEq_to_fragment off h2)
  | .eta h1 h2 h3 h4 h5 h6 => .eta (infer_to_fragment off h1) (red_to_fragment off h2) (defEq_to_fragment off h3) (defEq_to_fragment off h4) (infer_to_fragment off h5)
      (defEq_to_fragment off h6)
  | .proofIrrel h1 h2 h3 h4 h5 h6 h7 h8 => .proofIrrel (infer_to_fragment off h1) (infer_to_fragment off h2) (red_to_fragment off h3) h4 (infer_to_fragment off h5)
      (infer_to_fragment off h6) (red_to_fragment off h7) h8
  | .lams h1 => .lams (defEqLams_to_fragment off h1)

theorem defEqLams_to_fragment (off : Switch.on = false) {Γ : List Expr} {a b : Expr} : DefEqLams env Γ a b → Fragment.DefEqLams env Γ a b
  | .refl => .refl
  | .inner h1 h2 h3 h4 h5 => .inner (defEq_to_fragment off h1) (defEq_to_fragment off h2) (infer_to_fragment off h3) (infer_to_fragment off h4) (defEq_to_fragment off h5)
  | .outer h1 h2 => .outer (defEq_to_fragment off h1) (defEqLams_to_fragment off h2)

theorem defEqIn_to_fragment (off : Switch.on = false) {Γ : List Expr} {a b c : Expr} : DefEqIn env Γ a b c → Fragment.DefEqIn env Γ a b c
  | .of h1 => .of (defEq_to_fragment off h1)
  | .symm h1 => .symm (defEqIn_to_fragment off h1)
  | .lam h1 h2 => .lam (red_to_fragment off h1) (defEqIn_to_fragment off h2)
  | .eta h1 h2 => .eta (red_to_fragment off h1) (defEqIn_to_fragment off h2)

theorem infer_to_fragment (off : Switch.on = false) {Γ : List Expr} {a b : Expr} : Infer env Γ a b → Fragment.Infer env Γ a b
  | .bvar h1 => .bvar h1
  | .sort => .sort
  | .const h1 h2 => .const h1 h2
  | .pi h1 h2 h3 h4 => .pi (infer_to_fragment off h1) (red_to_fragment off h2) (infer_to_fragment off h3) (red_to_fragment off h4)
  | .lam h1 h2 h3 => .lam (infer_to_fragment off h1) (red_to_fragment off h2) (infer_to_fragment off h3)
  | .app h1 h2 h3 h4 => .app (infer_to_fragment off h1) (red_to_fragment off h2) (infer_to_fragment off h3) (defEq_to_fragment off h4)
  | .letE h1 h2 h3 h4 h5 => .letE (infer_to_fragment off h1) (red_to_fragment off h2) (infer_to_fragment off h3) (defEq_to_fragment off h4) (infer_to_fragment off h5)

end

mutual

theorem red_to_eta {Γ : List Expr} {a b : Expr} : Red env Γ a b → BoundedFragment.Eta.Red env Γ a b
  | .refl => .refl
  | .trans h1 h2 => .trans (red_to_eta h1) (red_to_eta h2)
  | .appFn h1 => .appFn (red_to_eta h1)
  | .beta => .beta
  | .zeta => .zeta
  | .delta h1 h2 h3 => .delta h1 h2 h3
  | .iota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 => .iota h1 h2 h3 h4 h5 (red_to_eta h6) h7 h8 h9 h10 h11 h12
      h13 h14 h15 (infer_to_eta h16) (defEq_to_eta h17) h18 h19 (fun p hp => infer_to_eta (h20 p hp)) (fun p hp => defEq_to_eta (h21 p hp)) h22 (fun p hp => defEq_to_eta
      (h23 p hp)) h24 h25 h26 (fun p hp => defEq_to_eta (h27 p hp))
  | .iotaProp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 => .iotaProp h1 h2 h3 h4 h5 (red_to_eta h6)
      h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 (fun p hp => infer_to_eta (h18 p hp)) (fun p hp => defEq_to_eta (h19 p hp)) h20 (fun p hp => defEq_to_eta (h21 p hp)) h22
      h23 h24 (fun p hp => defEq_to_eta (h25 p hp)) h26 h27 h28 h29 h30
  | .iotaNested h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 => .iotaNested h1 h2 h3 h4 h5 (red_to_eta h6)
      h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 (infer_to_eta h17) (defEq_to_eta h18) h19 h20 (fun p hp => infer_to_eta (h21 p hp)) (fun p hp => defEq_to_eta (h22 p hp)) h23
      h24 (fun p hp => defEq_to_eta (h25 p hp)) h26 h27 h28 (fun p hp => defEq_to_eta (h29 p hp))
  | .iotaSlot h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 => .iotaSlot h1 h2 h3 h4 h5 (red_to_eta h6) h7 h8 h9 h10 h11 h12
      h13 h14 h15 h16 h17 (fun p hp => infer_to_eta (h18 p hp)) (fun p hp => defEq_to_eta (h19 p hp)) h20 (fun p hp => defEq_to_eta (h21 p hp)) h22 h23 h24 (fun p hp =>
      defEq_to_eta (h25 p hp))
  | .iotaNestedSlot h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 => .iotaNestedSlot h1 h2 h3 h4 h5 (red_to_eta h6)
      h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 (fun p hp => infer_to_eta (h19 p hp)) (fun p hp => defEq_to_eta (h20 p hp)) h21 h22 (fun p hp => defEq_to_eta (h23 p
      hp)) h24 h25 h26 (fun p hp => defEq_to_eta (h27 p hp))
  | .iotaStrict h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 => .iotaStrict h1 h2 h3 h4 h5 (red_to_eta h6) h7 h8
      h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 (fun p hp => defEq_to_eta (h24 p hp)) h25 h26 h27 (fun p hp => defEq_to_eta (h28 p hp))
  | .iotaNestedStrict h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 => .iotaNestedStrict h1 h2 h3 h4 h5
      (red_to_eta h6) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 (fun p hp => defEq_to_eta (h26 p hp)) h27 h28 h29 (fun p hp => defEq_to_eta
      (h30 p hp))
  | .iotaK h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => .iotaK h1 h2 h3 h4 h5 h6 h7 (infer_to_eta h8) (red_to_eta h9) (infer_to_eta h10) (defEq_to_eta h11)
  | .etaStruct _ h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 => .etaStruct h2 h3 h4 h5 h6 h7 h8 h9 (infer_to_eta h10) (red_to_eta h11) h12 (fun p hp => infer_to_eta (h13
      p hp)) (fun p hp => red_to_eta (h14 p hp))

theorem defEq_to_eta {Γ : List Expr} {a b : Expr} : DefEq env Γ a b → BoundedFragment.Eta.DefEq env Γ a b
  | .refl => .refl
  | .symm h1 => .symm (defEq_to_eta h1)
  | .redL h1 h2 => .redL (red_to_eta h1) (defEq_to_eta h2)
  | .sort h1 => .sort h1
  | .const h1 => .const h1
  | .pi h1 h2 => .pi (defEq_to_eta h1) (defEq_to_eta h2)
  | .lam h1 h2 h3 h4 h5 => .lam (defEq_to_eta h1) (defEq_to_eta h2) (infer_to_eta h3) (infer_to_eta h4) (defEq_to_eta h5)
  | .lamProp h1 h2 h3 h4 h5 => .lamProp (defEq_to_eta h1) (defEq_to_eta h2) (infer_to_eta h3) (red_to_eta h4) h5
  | .lamConst h1 h2 h3 h4 => .lamConst (defEq_to_eta h1) (defEq_to_eta h2) h3 h4
  | .etaProp h1 h2 h3 h4 h5 h6 h7 => .etaProp (infer_to_eta h1) (red_to_eta h2) (defEq_to_eta h3) (defEq_to_eta h4) (infer_to_eta h5) (red_to_eta h6) h7
  | .appIn h1 h2 h3 h4 => .appIn (defEq_to_eta h1) (infer_to_eta h2) (red_to_eta h3) (defEqIn_to_eta h4)
  | .app h1 h2 => .app (defEq_to_eta h1) (defEq_to_eta h2)
  | .eta h1 h2 h3 h4 h5 h6 => .eta (infer_to_eta h1) (red_to_eta h2) (defEq_to_eta h3) (defEq_to_eta h4) (infer_to_eta h5) (defEq_to_eta h6)
  | .proofIrrel h1 h2 h3 h4 h5 h6 h7 h8 => .proofIrrel (infer_to_eta h1) (infer_to_eta h2) (red_to_eta h3) h4 (infer_to_eta h5) (infer_to_eta h6) (red_to_eta h7) h8
  | .lams h1 => .lams (defEqLams_to_eta h1)

theorem defEqLams_to_eta {Γ : List Expr} {a b : Expr} : DefEqLams env Γ a b → BoundedFragment.Eta.DefEqLams env Γ a b
  | .refl => .refl
  | .inner h1 h2 h3 h4 h5 => .inner (defEq_to_eta h1) (defEq_to_eta h2) (infer_to_eta h3) (infer_to_eta h4) (defEq_to_eta h5)
  | .outer h1 h2 => .outer (defEq_to_eta h1) (defEqLams_to_eta h2)

theorem defEqIn_to_eta {Γ : List Expr} {a b c : Expr} : DefEqIn env Γ a b c → BoundedFragment.Eta.DefEqIn env Γ a b c
  | .of h1 => .of (defEq_to_eta h1)
  | .symm h1 => .symm (defEqIn_to_eta h1)
  | .lam h1 h2 => .lam (red_to_eta h1) (defEqIn_to_eta h2)
  | .eta h1 h2 => .eta (red_to_eta h1) (defEqIn_to_eta h2)

theorem infer_to_eta {Γ : List Expr} {a b : Expr} : Infer env Γ a b → BoundedFragment.Eta.Infer env Γ a b
  | .bvar h1 => .bvar h1
  | .sort => .sort
  | .const h1 h2 => .const h1 h2
  | .pi h1 h2 h3 h4 => .pi (infer_to_eta h1) (red_to_eta h2) (infer_to_eta h3) (red_to_eta h4)
  | .lam h1 h2 h3 => .lam (infer_to_eta h1) (red_to_eta h2) (infer_to_eta h3)
  | .app h1 h2 h3 h4 => .app (infer_to_eta h1) (red_to_eta h2) (infer_to_eta h3) (defEq_to_eta h4)
  | .letE h1 h2 h3 h4 h5 => .letE (infer_to_eta h1) (red_to_eta h2) (infer_to_eta h3) (defEq_to_eta h4) (infer_to_eta h5)

end

end ProvedCore.Sw
