import ProvedCore.Numbers.Strings
/-! Statements that must NOT compile: each is the true one beside it with one thing made wrong. This project's build script (not published) counts
one error per line `-- must fail`. The true statements at the end must give no error. -/
open Fragment ProvedCore.Numbers
variable {env : Env} {Γ : List Expr} {a b : Expr} {m n : Nat}
-- must fail: the wrong truth value
example (h : BleOk env) (ha : IsNum env Γ a 5) (hb : IsNum env Γ b 3) :
    ERed env Γ (app2 (.const "Nat.ble" []) a b) (boolE true) := ble_red h ha hb
-- must fail: the arguments swapped
example (h : BleOk env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    ERed env Γ (app2 (.const "Nat.ble" []) a b) (boolE (Nat.ble n m)) := ble_red h ha hb
-- must fail: one more than the sum
example (h : AddOk env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.add" []) a b) (m + n + 1) := add_num h ha hb
-- must fail: two numbers, not one
example (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) : EEq env Γ a b := ha.defEq hb
-- must fail: no fact about the environment
example (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    ERed env Γ (app2 (.const "Nat.ble" []) a b) (boolE (Nat.ble m n)) := ble_red (by assumption) ha hb
-- must fail: a surrogate is no character
example (h : CharOk env) (ha : IsNum env Γ a 55296) :
    ERed env Γ (.app (.const "Char.ofNat" []) a) (charE a (validProof a 55296)) :=
  charOfNat_red h ha (by unfold Nat.isValidChar; omega)
-- must fail: the wrong power
example (h : PowOk env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.pow" []) a b) (n ^ m) := pow_num h ha hb
-- the true ones
example (h : CharOk env) (ha : IsNum env Γ a 57344) :
    ERed env Γ (.app (.const "Char.ofNat" []) a) (charE a (validProof a 57344)) :=
  charOfNat_red h ha (by unfold Nat.isValidChar; omega)
example (h : BleOk env) (ha : IsNum env Γ a 5) (hb : IsNum env Γ b 3) :
    ERed env Γ (app2 (.const "Nat.ble" []) a b) (boolE false) := ble_red h ha hb
example (ha : IsNum env Γ a m) (hb : IsNum env Γ b m) : EEq env Γ a b := ha.defEq hb
