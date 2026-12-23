/- SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `eval_congr_of_paramsIn` and `substVal_eq_valOf` below restate con-leche's `Level.eval_congr` (its Hygiene.lean) and
`valOf_map_eval` (its IndCommon.lean), at con-leche 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified.)
Part of bounded-fragment. New: the decidable level census (what it checks is listed
below). -/
import BoundedFragment.Below

/-!
# The decidable level census (V-free)

`levelCensus N A ds` is a `Bool` that checks, for a list of declarations `ds`, a bound `N` and a list
`A` of admissible (constant, valuation) pairs, the following:

* **scope**: every stored constant's level parameters are distinct, and every level in its syntax
  (type, a definition's value, a recursor's rules' right-hand sides, and a theorem's proof) mentions
  only them;
* **closure and height**: for every stored constant `c` and every `(c, vs) ∈ A` with `vs` as long as
  the constant's parameter list `ps`, every node of that syntax, evaluated at `valOf ps vs`, is a sort
  below `N` or a constant `d ls` with `(d, ls.map (Level.eval (valOf ps vs))) ∈ A`;
* **block-uniform**: for an inductive block, every `(S.name, vs) ∈ A` gives `(k.name, vs) ∈ A` for
  each constructor `k`;
* **no hole**: a hole makes the census `false`.

`levelCensus_sound` turns `levelCensus N A ds = true` into the semantic invariant
`DeclsBelow (fun c vs => (c, vs) ∈ A) N ds` of `Below.lean`. The step from the canonical valuation
`valOf ps vs` to an arbitrary use `(φ, ls)` goes through `below_instL` and the scope check: the two
valuations `Level.substVal φ ps ls` and `valOf ps (ls.map (Level.eval φ))` agree on every parameter
in `ps` (both read the first occurrence), and `Below` reads a valuation only at the parameters a term
uses. (The distinctness check is part of the census by design, and is exported by
`levelCensus_lparams_nodup`; the soundness proof does not need it.)

`censusCovers A ds` (every stored constant has an entry in `A` at its parameter count) is a separate
check with its own lemma, so that a test can tell which part fails. `censusClosure` computes a
candidate `A`.

**Written for the kernel.** Everything is plain structural recursion over lists, terms and a small
trie, with `Nat`, `List Nat` and `Name` equalities decided, so that the kernel can evaluate the census
by `decide +kernel` (no well-founded recursion, no `Decidable` instance over a large proposition).
Measured on Lean 4.36 (this project's runs): the kernel decides an equality of two `String`
literals in about 0.4 ms (a string is its UTF-8 bytes, which the kernel computes from the literal),
against about 0.02 ms for a `Nat` comparison, and it caches what it computes for a closed term. So
names are compared through `nameHash` (a hash of the bytes, computed once per distinct name) and a
string equality is decided only within one hash bucket. Every lookup (a constant node's pair, a
stored constant's entries, a family's entries) goes through `censusTrie A`, a binary trie on the hash
whose buckets hold the pairs of `A`, so a lookup costs ten `Nat` steps and a bucket of one or two
entries, not a scan of `A`. The hash is a filter only: a pair is always confirmed by
`decide (p.1 = c)`, and the proofs use only that the trie holds exactly the pairs of `A`
(`all_censusTrie`, `mem_find_censusTrie`), no property of the hash. On synthetic lists of 401
literal-named definitions (403 pairs), the kernel evaluates the census in about 3 s and the closure in
about 8 s (CensusTests.lean; the log is not published); a scan of `A` per node with string equality took
about ten times as long and ran out of memory at that size.
-/

namespace BoundedFragment
open Fragment

/-! ## Names: a hash, and a trie on it -/

/-- A hash of a list of bytes, below 1024. -/
def bytesHash : List UInt8 → Nat
  | [] => 7
  | b :: bs => (bytesHash bs * 31 + b.toNat) % 1024

/-- A hash of a name's UTF-8 bytes, below 1024 (a filter only; see the module header). -/
def nameHash (c : Name) : Nat := bytesHash c.toByteArray.data.toList

/-- A binary trie on the bits of a hash, whose leaves hold entries. -/
inductive HashTrie (α : Type) where
  /-- A bucket. -/
  | leaf (es : List α)
  /-- Split on the low bit of the hash: `0` left, `1` right. -/
  | node (z o : HashTrie α)

namespace HashTrie

variable {α : Type}

/-- The full trie of depth `d` with empty buckets. -/
def empty : Nat → HashTrie α
  | 0 => .leaf []
  | d + 1 => .node (empty d) (empty d)

/-- Insert an entry at a hash. -/
def insert (e : α) : HashTrie α → Nat → HashTrie α
  | .leaf es, _ => .leaf (e :: es)
  | .node z o, h =>
    bif Nat.beq (h % 2) 0 then .node (insert e z (h / 2)) o else .node z (insert e o (h / 2))

/-- The bucket of a hash. -/
def find : HashTrie α → Nat → List α
  | .leaf es, _ => es
  | .node z o, h => bif Nat.beq (h % 2) 0 then find z (h / 2) else find o (h / 2)

/-- Every entry of the trie satisfies `P`. -/
def All (P : α → Prop) : HashTrie α → Prop
  | .leaf es => ∀ e ∈ es, P e
  | .node z o => All P z ∧ All P o

end HashTrie

/-- The trie of the admissible pairs, by the hash of the constant's name (depth 10). -/
def censusTrie (A : List (Name × List Nat)) : HashTrie (Name × List Nat) :=
  A.foldl (fun t e => t.insert e (nameHash e.1)) (HashTrie.empty 10)

/-- `(c, vs)` is in the trie's bucket for `c` (so, by `allIn_censusTrie`, in `A`). -/
def trieMem (T : HashTrie (Name × List Nat)) (c : Name) (vs : List Nat) : Bool :=
  (T.find (nameHash c)).any fun p => decide (p.2 = vs) && decide (p.1 = c)

/-- `(c, vs) ∈ A`, as a `Bool`, by a scan of `A` with the hash compared first. -/
def pairMem (A : List (Name × List Nat)) (c : Name) (vs : List Nat) : Bool :=
  A.any fun p => Nat.beq (nameHash p.1) (nameHash c) && decide (p.2 = vs) && decide (p.1 = c)

/-! ## The census -/

/-- The level parameters are pairwise distinct, as a `Bool`. -/
def nodupB : List Name → Bool
  | [] => true
  | p :: ps => !decide (p ∈ ps) && nodupB ps

/-- The syntax a stored constant's kind carries: a definition's value, a recursor's rules'
right-hand sides. -/
def kindRoots : ConstKind → List Expr
  | .defn v => [v]
  | .recursor _ _ _ _ rules => rules.map (·.rhs)
  | .induct _ _ _ _ => []
  | .ctor _ _ _ => []
  | .assumed => []

/-- The syntax of a stored constant that `CIBelow` reads: its type, then `kindRoots`. -/
def ciRoots (ci : ConstInfo) : List Expr := ci.type :: kindRoots ci.kind

/-- Every node of a term, evaluated at `φ`, is a sort below `N` or a constant at a valuation in the
trie `T`. -/
def checkExpr (N : Nat) (T : HashTrie (Name × List Nat)) (φ : Name → Nat) : Expr → Bool
  | .bvar _ => true
  | .sort u => decide (Level.eval φ u < N)
  | .const c ls => trieMem T c (ls.map (Level.eval φ))
  | .app f a => checkExpr N T φ f && checkExpr N T φ a
  | .lam d b => checkExpr N T φ d && checkExpr N T φ b
  | .pi d b => checkExpr N T φ d && checkExpr N T φ b
  | .letE U v b => checkExpr N T φ U && checkExpr N T φ v && checkExpr N T φ b

/-- Scope of one stored entry: distinct parameters, every root's levels among them. -/
def entryScoped (ps : List Name) (roots : List Expr) : Bool :=
  nodupB ps && roots.all fun e => e.lparamsIn ps

/-- The entries of the trie `T` for the constant `c` with `n` parameters (its bucket, filtered). -/
def entriesFor (T : HashTrie (Name × List Nat)) (c : Name) (n : Nat) : List (Name × List Nat) :=
  (T.find (nameHash c)).filter fun p => decide (p.2.length = n) && decide (p.1 = c)

/-- Closure and height of one stored entry `c` (parameters `ps`, syntax `roots`): at every entry of
the trie for `c` of the right length, every root passes `checkExpr` at the canonical valuation. -/
def entryClosed (N : Nat) (T : HashTrie (Name × List Nat)) (c : Name) (ps : List Name)
    (roots : List Expr) : Bool :=
  (entriesFor T c ps.length).all fun p => roots.all (checkExpr N T (valOf ps p.2))

/-- Scope of a declaration: every stored entry, and a theorem's proof with its constant. -/
def declScoped : Decl → Bool
  | .defn _ ci => entryScoped ci.lparams (ciRoots ci)
  | .thm _ ci v => entryScoped ci.lparams (ciRoots ci ++ [v])
  | .ind S => (Decl.ind S).stores.all fun p => entryScoped p.2.lparams (ciRoots p.2)
  | .hole _ _ _ => false

/-- Closure and height of a declaration: every stored entry, and a theorem's proof with its
constant. -/
def declClosed (N : Nat) (T : HashTrie (Name × List Nat)) : Decl → Bool
  | .defn c ci => entryClosed N T c ci.lparams (ciRoots ci)
  | .thm c ci v => entryClosed N T c ci.lparams (ciRoots ci ++ [v])
  | .ind S => (Decl.ind S).stores.all fun p => entryClosed N T p.1 p.2.lparams (ciRoots p.2)
  | .hole _ _ _ => false

/-- Block-uniformity of a declaration: an inductive block admits its constructors wherever the trie
admits its family. -/
def declUniform (T : HashTrie (Name × List Nat)) : Decl → Bool
  | .ind S => ((T.find (nameHash S.name)).filter fun p => decide (p.1 = S.name)).all
      fun p => S.ctors.all fun k => trieMem T k.name p.2
  | .defn _ _ => true
  | .thm _ _ _ => true
  | .hole _ _ _ => true

/-- The scope part of the census. -/
def censusScoped (ds : List Decl) : Bool := ds.all declScoped

/-- The closure-and-height part of the census. -/
def censusClosed (N : Nat) (A : List (Name × List Nat)) (ds : List Decl) : Bool :=
  ds.all (declClosed N (censusTrie A))

/-- The block-uniform part of the census. -/
def censusUniform (A : List (Name × List Nat)) (ds : List Decl) : Bool :=
  ds.all (declUniform (censusTrie A))

/-- **The level census**: scope, closure and height, block-uniformity; a hole fails
it. Coverage (every constant has an entry in `A`) is `censusCovers`, checked separately. -/
def levelCensus (N : Nat) (A : List (Name × List Nat)) (ds : List Decl) : Bool :=
  censusScoped ds && censusClosed N A ds && censusUniform A ds

/-- **Coverage**: every constant the declarations store has at least one entry in `A` whose
valuation has its parameter count (so no clause of the bounded conclusion is vacuous for lack of
an admissible valuation). -/
def censusCovers (A : List (Name × List Nat)) (ds : List Decl) : Bool :=
  ds.all fun d => d.stores.all fun p =>
    ((censusTrie A).find (nameHash p.1)).any fun q =>
      decide (q.2.length = p.2.lparams.length) && decide (q.1 = p.1)

/-! ## The closure (a candidate `A`) -/

/-- The constant nodes of a term, with their levels. -/
def exprConsts : Expr → List (Name × List Level)
  | .bvar _ => []
  | .sort _ => []
  | .const c ls => [(c, ls)]
  | .app f a => exprConsts f ++ exprConsts a
  | .lam d b => exprConsts d ++ exprConsts b
  | .pi d b => exprConsts d ++ exprConsts b
  | .letE U v b => exprConsts U ++ exprConsts v ++ exprConsts b

/-- The stored entries of a declaration as (name, parameters, syntax), a theorem's proof with its
constant. -/
def declEntries : Decl → List (Name × List Name × List Expr)
  | .defn c ci => [(c, ci.lparams, ciRoots ci)]
  | .thm c ci v => [(c, ci.lparams, ciRoots ci ++ [v])]
  | .ind S => (Decl.ind S).stores.map fun p => (p.1, p.2.lparams, ciRoots p.2)
  | .hole c ps U => [(c, ps, [U])]

/-- The inductive block of a declaration, if it is one. -/
def declBlocks : Decl → List IndSpec
  | .ind S => [S]
  | .defn _ _ => []
  | .thm _ _ _ => []
  | .hole _ _ _ => []

/-- The pairs one closure step adds from `(c, vs)`: the constant nodes of the syntax of every entry
named `c` with `vs.length` parameters, evaluated at `valOf ps vs`; and, if `c` is a block's family,
its constructors at `vs`. (The entries and blocks are looked up in tries by the name's hash.) -/
def closureSucc (ents : HashTrie (Name × List Name × List Expr)) (blocks : HashTrie IndSpec)
    (c : Name) (vs : List Nat) : List (Name × List Nat) :=
  (((ents.find (nameHash c)).filter fun e => decide (e.2.1.length = vs.length) && decide (e.1 = c)).flatMap
      fun e => e.2.2.flatMap fun r =>
        (exprConsts r).map fun q => (q.1, q.2.map (Level.eval (valOf e.2.1 vs)))) ++
    (((blocks.find (nameHash c)).filter fun S => decide (S.name = c)).flatMap fun S =>
      S.ctors.map fun k => (k.name, vs))

/-- The work-list loop of the closure: `fuel` steps at most; `seen` is the trie of `acc`. -/
def closureGo (ents : HashTrie (Name × List Name × List Expr)) (blocks : HashTrie IndSpec) :
    Nat → List (Name × List Nat) → List (Name × List Nat) → HashTrie (Name × List Nat) →
      List (Name × List Nat)
  | 0, _, acc, _ => acc
  | _ + 1, [], acc, _ => acc
  | fuel + 1, (c, vs) :: work, acc, seen =>
    bif trieMem seen c vs then closureGo ents blocks fuel work acc seen
    else closureGo ents blocks fuel (closureSucc ents blocks c vs ++ work) ((c, vs) :: acc)
      (seen.insert (c, vs) (nameHash c))

/-- **A candidate admissible set**: every stored constant at its all-zero valuation
(a closed declaration's is `[]`), closed under the constant nodes of reached syntax and
block-uniform, by a work-list loop of at most `fuel` steps (each step takes one pair off the list).
Its correctness needs no proof: its output is meant to be checked by `levelCensus`, whose soundness
is what a theorem uses. If the fuel runs out, the result may lack pairs that the census asks for, and then the
census rejects it. -/
def censusClosure (fuel : Nat) (ds : List Decl) : List (Name × List Nat) :=
  let ents := ds.flatMap declEntries
  let entsT := ents.foldl (fun t e => t.insert e (nameHash e.1)) (HashTrie.empty 10)
  let blocksT := (ds.flatMap declBlocks).foldl (fun t S => t.insert S (nameHash S.name))
    (HashTrie.empty 10)
  (closureGo entsT blocksT fuel (ents.map fun e => (e.1, e.2.1.map fun _ => 0)) []
    (HashTrie.empty 10)).reverse

/-! ## Lemmas about the pieces -/

namespace HashTrie

variable {α : Type} {P : α → Prop}

/-- The empty trie satisfies anything. -/
theorem all_empty : ∀ d : Nat, (empty d : HashTrie α).All P
  | 0 => by simp [empty, All]
  | d + 1 => by
    simp only [empty, All]
    exact ⟨all_empty d, all_empty d⟩

/-- Inserting an entry that satisfies `P` keeps `All P`. -/
theorem all_insert {e : α} (he : P e) : ∀ (t : HashTrie α) (h : Nat), t.All P → (t.insert e h).All P
  | .leaf es, _, ht => by
    simp only [insert, All] at ht ⊢
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact he
    · exact ht x hx
  | .node z o, h, ht => by
    simp only [All] at ht
    cases hb : Nat.beq (h % 2) 0 <;> simp only [insert, hb, Bool.cond_true, Bool.cond_false, All]
    · exact ⟨ht.1, all_insert he o (h / 2) ht.2⟩
    · exact ⟨all_insert he z (h / 2) ht.1, ht.2⟩

/-- Every entry of a bucket of an `All P` trie satisfies `P`. -/
theorem all_find : ∀ (t : HashTrie α) (h : Nat), t.All P → ∀ e ∈ t.find h, P e
  | .leaf es, _, ht => by simpa only [find, All] using ht
  | .node z o, h, ht => by
    simp only [All] at ht
    cases hb : Nat.beq (h % 2) 0 <;> simp only [find, hb, Bool.cond_true, Bool.cond_false]
    · exact all_find o (h / 2) ht.2
    · exact all_find z (h / 2) ht.1

/-- An inserted entry is in the bucket of its hash. -/
theorem mem_find_insert_self (e : α) : ∀ (t : HashTrie α) (h : Nat), e ∈ (t.insert e h).find h
  | .leaf es, _ => by simp [insert, find]
  | .node z o, h => by
    cases hb : Nat.beq (h % 2) 0 <;> simp only [insert, find, hb, Bool.cond_true, Bool.cond_false]
    · exact mem_find_insert_self e o (h / 2)
    · exact mem_find_insert_self e z (h / 2)

/-- Inserting keeps every bucket's entries. -/
theorem mem_find_insert_of_mem (e : α) : ∀ (t : HashTrie α) (h h' : Nat) (x : α),
    x ∈ t.find h' → x ∈ (t.insert e h).find h'
  | .leaf es, _, _, x, hx => by
    simp only [insert, find] at hx ⊢
    exact List.mem_cons_of_mem _ hx
  | .node z o, h, h', x, hx => by
    cases hb : Nat.beq (h % 2) 0 <;> cases hb' : Nat.beq (h' % 2) 0 <;>
      simp only [insert, find, hb, hb', Bool.cond_true, Bool.cond_false] at hx ⊢
    · exact mem_find_insert_of_mem e o (h / 2) (h' / 2) x hx
    · exact hx
    · exact hx
    · exact mem_find_insert_of_mem e z (h / 2) (h' / 2) x hx

end HashTrie

/-- Folding insertions of entries that satisfy `P` keeps `All P`. -/
theorem all_foldl_insert {α : Type} {P : α → Prop} (key : α → Nat) :
    ∀ (B : List α) (t : HashTrie α), t.All P → (∀ e ∈ B, P e) →
      (B.foldl (fun t e => t.insert e (key e)) t).All P
  | [], _, ht, _ => ht
  | e :: B, t, ht, hB =>
    all_foldl_insert key B _ (HashTrie.all_insert (hB e (by simp)) t _ ht)
      (fun x hx => hB x (by simp [hx]))

/-- Every entry of the census trie is in `A`. -/
theorem all_censusTrie (A : List (Name × List Nat)) : (censusTrie A).All (· ∈ A) :=
  all_foldl_insert _ A _ (HashTrie.all_empty 10) (fun _ h => h)

/-- Folding insertions: an entry of the list, or of a bucket before, is in its bucket after. -/
theorem mem_find_foldl_insert {α : Type} (key : α → Nat) : ∀ (B : List α) (t : HashTrie α) (x : α),
    (x ∈ B ∨ x ∈ t.find (key x)) → x ∈ (B.foldl (fun t e => t.insert e (key e)) t).find (key x)
  | [], t, x, h => by simpa using h
  | e :: B, t, x, h => mem_find_foldl_insert key B _ x (by
      rcases h with h | h
      · rcases List.mem_cons.1 h with heq | h
        · subst heq
          exact .inr (HashTrie.mem_find_insert_self _ _ _)
        · exact .inl h
      · exact .inr (HashTrie.mem_find_insert_of_mem e t (key e) (key x) x h))

/-- Every pair of `A` is in the census trie's bucket for its name. -/
theorem mem_find_censusTrie {A : List (Name × List Nat)} {e : Name × List Nat} (h : e ∈ A) :
    e ∈ (censusTrie A).find (nameHash e.1) :=
  mem_find_foldl_insert (fun e : Name × List Nat => nameHash e.1) A _ e (.inl h)

/-- `trieMem` on a trie whose entries are in `A` gives membership in `A`. -/
theorem mem_of_trieMem {A : List (Name × List Nat)} {T : HashTrie (Name × List Nat)}
    (hT : T.All (· ∈ A)) {c : Name} {vs : List Nat} (h : trieMem T c vs = true) : (c, vs) ∈ A := by
  unfold trieMem at h
  obtain ⟨⟨d, ws⟩, hp, hb⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨h2, h1⟩ := hb
  subst h2
  subst h1
  exact HashTrie.all_find T _ hT _ hp

/-- `pairMem` decides membership. -/
theorem pairMem_iff {A : List (Name × List Nat)} {c : Name} {vs : List Nat} :
    pairMem A c vs = true ↔ (c, vs) ∈ A := by
  unfold pairMem
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨d, ws⟩, h, hb⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨-, h2⟩, h1⟩ := hb
    subst h2
    subst h1
    exact h
  · intro h
    exact ⟨(c, vs), h, by simp [Nat.beq_refl]⟩

/-- `nodupB` decides `List.Nodup`. -/
theorem nodupB_sound : ∀ {ps : List Name}, nodupB ps = true → ps.Nodup
  | [], _ => List.nodup_nil
  | p :: ps, h => by
    simp [nodupB] at h
    exact List.nodup_cons.2 ⟨h.1, nodupB_sound h.2⟩

/-- A definition's value is among the roots. -/
theorem mem_ciRoots_of_value {ci : ConstInfo} {v : Expr} (h : ci.value? = some v) :
    v ∈ ciRoots ci := by
  rcases ci with ⟨ps, U, k⟩
  cases k with
  | defn w =>
    simp only [ConstInfo.value?, ConstKind.value?, Option.some.injEq] at h
    subst h
    simp [ciRoots, kindRoots]
  | induct _ _ _ _ => simp [ConstInfo.value?, ConstKind.value?] at h
  | ctor _ _ _ => simp [ConstInfo.value?, ConstKind.value?] at h
  | recursor _ _ _ _ _ => simp [ConstInfo.value?, ConstKind.value?] at h
  | assumed => simp [ConstInfo.value?, ConstKind.value?] at h

/-- A recursor rule's right-hand side is among the roots. -/
theorem mem_ciRoots_of_rule {ci : ConstInfo} {nP nM nm nI : Nat} {rules : List RecRule}
    {rl : RecRule} (hk : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules) :
    rl.rhs ∈ ciRoots ci := by
  simp only [ciRoots, hk, kindRoots]
  exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨rl, hrl, rfl⟩)

/-- `checkExpr` is sound for `Below` at the same valuation, for a trie whose entries are in `A`. -/
theorem checkExpr_sound {N : Nat} {A : List (Name × List Nat)} {T : HashTrie (Name × List Nat)}
    (hT : T.All (· ∈ A)) {φ : Name → Nat} :
    ∀ e : Expr, checkExpr N T φ e = true → Below (fun c vs => (c, vs) ∈ A) N φ e
  | .bvar _, _ => below_bvar.2 trivial
  | .sort u, h => by
    simp only [checkExpr, decide_eq_true_eq] at h
    exact below_sort.2 h
  | .const c ls, h => by
    simp only [checkExpr] at h
    exact below_const.2 (mem_of_trieMem hT h)
  | .app f a, h => by
    simp only [checkExpr, Bool.and_eq_true] at h
    exact below_app.2 ⟨checkExpr_sound hT f h.1, checkExpr_sound hT a h.2⟩
  | .lam d b, h => by
    simp only [checkExpr, Bool.and_eq_true] at h
    exact below_lam.2 ⟨checkExpr_sound hT d h.1, checkExpr_sound hT b h.2⟩
  | .pi d b, h => by
    simp only [checkExpr, Bool.and_eq_true] at h
    exact below_pi.2 ⟨checkExpr_sound hT d h.1, checkExpr_sound hT b h.2⟩
  | .letE U v b, h => by
    simp only [checkExpr, Bool.and_eq_true] at h
    exact below_letE.2 ⟨checkExpr_sound hT U h.1.1, checkExpr_sound hT v h.1.2,
      checkExpr_sound hT b h.2⟩

/-! ## The valuation: `Below` reads only the parameters a term uses -/

/-- A level whose parameters are among `ps` evaluates alike at valuations agreeing on `ps`. -/
theorem eval_congr_of_paramsIn {ps : List Name} {φ₁ φ₂ : Name → Nat}
    (h : ∀ n ∈ ps, φ₁ n = φ₂ n) : ∀ l : Level, l.paramsIn ps = true →
      Level.eval φ₁ l = Level.eval φ₂ l
  | .zero, _ => rfl
  | .succ l, hl => by
    simp only [Level.paramsIn] at hl
    simp [eval_congr_of_paramsIn h l hl]
  | .max a b, hl => by
    simp only [Level.paramsIn, Bool.and_eq_true] at hl
    simp [eval_congr_of_paramsIn h a hl.1, eval_congr_of_paramsIn h b hl.2]
  | .imax a b, hl => by
    simp only [Level.paramsIn, Bool.and_eq_true] at hl
    simp [eval_congr_of_paramsIn h a hl.1, eval_congr_of_paramsIn h b hl.2]
  | .param n, hl => by
    simp only [Level.paramsIn, List.contains_iff_mem] at hl
    exact h n hl

/-- A term whose level parameters are among `ps` is `Below` alike at valuations agreeing on `ps`. -/
theorem below_congr_of_lparamsIn {adm : Name → List Nat → Prop} {N : Nat} {ps : List Name}
    {φ₁ φ₂ : Name → Nat} (h : ∀ n ∈ ps, φ₁ n = φ₂ n) : ∀ e : Expr, e.lparamsIn ps = true →
      (Below adm N φ₁ e ↔ Below adm N φ₂ e)
  | .bvar _, _ => Iff.rfl
  | .sort u, he => by
    simp only [Expr.lparamsIn] at he
    rw [below_sort, below_sort, eval_congr_of_paramsIn h u he]
  | .const c ls, he => by
    simp only [Expr.lparamsIn, List.all_eq_true] at he
    have hm : ls.map (Level.eval φ₁) = ls.map (Level.eval φ₂) :=
      List.map_congr_left fun l hl => eval_congr_of_paramsIn h l (he l hl)
    rw [below_const, below_const, hm]
  | .app f a, he => by
    simp only [Expr.lparamsIn, Bool.and_eq_true] at he
    rw [below_app, below_app]
    exact and_congr (below_congr_of_lparamsIn h f he.1) (below_congr_of_lparamsIn h a he.2)
  | .lam d b, he => by
    simp only [Expr.lparamsIn, Bool.and_eq_true] at he
    rw [below_lam, below_lam]
    exact and_congr (below_congr_of_lparamsIn h d he.1) (below_congr_of_lparamsIn h b he.2)
  | .pi d b, he => by
    simp only [Expr.lparamsIn, Bool.and_eq_true] at he
    rw [below_pi, below_pi]
    exact and_congr (below_congr_of_lparamsIn h d he.1) (below_congr_of_lparamsIn h b he.2)
  | .letE T v b, he => by
    simp only [Expr.lparamsIn, Bool.and_eq_true] at he
    rw [below_letE, below_letE]
    exact and_congr (below_congr_of_lparamsIn h T he.1.1)
      (and_congr (below_congr_of_lparamsIn h v he.1.2) (below_congr_of_lparamsIn h b he.2))

/-- Looking a name up in a zip with a mapped list maps the result. -/
theorem lookup_zip_map {β γ : Type} (f : β → γ) : ∀ (ps : List Name) (ls : List β) (n : Name),
    (ps.zip (ls.map f)).lookup n = ((ps.zip ls).lookup n).map f
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, l :: ls, n => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hp : n = p
    · subst hp
      simp
    · have h' : (n == p) = false := by simpa using hp
      simp [h', lookup_zip_map f ps ls n]

/-- A parameter of `ps` is found in a zip with a list of `ps`'s length. -/
theorem lookup_zip_isSome {β : Type} : ∀ (ps : List Name) (ls : List β) (n : Name), n ∈ ps →
    ps.length = ls.length → ∃ l, (ps.zip ls).lookup n = some l
  | [], _, _, hn, _ => by simp at hn
  | _ :: _, [], _, _, hlen => by simp at hlen
  | p :: ps, l :: ls, n, hn, hlen => by
    by_cases hp : n = p
    · subst hp
      exact ⟨l, by simp⟩
    · have h' : (n == p) = false := by simpa using hp
      obtain ⟨l', hl'⟩ :=
        lookup_zip_isSome ps ls n ((List.mem_cons.1 hn).resolve_left hp) (by simpa using hlen)
      exact ⟨l', by simp [List.zip_cons_cons, List.lookup_cons, h', hl']⟩

/-- On the parameters, the valuation a level instantiation amounts to is the canonical valuation of
the evaluated levels. -/
theorem substVal_eq_valOf {φ : Name → Nat} {ps : List Name} {ls : List Level}
    (hlen : ls.length = ps.length) :
    ∀ n ∈ ps, Level.substVal φ ps ls n = valOf ps (ls.map (Level.eval φ)) n := by
  intro n hn
  obtain ⟨l, hl⟩ := lookup_zip_isSome ps ls n hn hlen.symm
  unfold Level.substVal Level.lookupLevel valOf
  rw [lookup_zip_map, hl] <;> rfl


/-! ## Soundness

The soundness lemmas take a trie `T` with two properties of `censusTrie A`: every entry of `T` is in
`A` (`all_censusTrie`), and every pair of `A` is in `T`'s bucket for its name
(`mem_find_censusTrie`). -/

/-- An admitted pair is among the entries `entriesFor` selects for its name and length. -/
theorem mem_entriesFor {A : List (Name × List Nat)} {T : HashTrie (Name × List Nat)}
    (hC : ∀ e ∈ A, e ∈ T.find (nameHash e.1)) {c : Name} {vs : List Nat} (h : (c, vs) ∈ A) :
    (c, vs) ∈ entriesFor T c vs.length :=
  List.mem_filter.2 ⟨hC _ h, by simp⟩

/-- One stored entry: from scope and closure, every root is `Below` at every admissible use. -/
theorem entry_sound {N : Nat} {A : List (Name × List Nat)} {T : HashTrie (Name × List Nat)}
    (hT : T.All (· ∈ A)) (hC : ∀ e ∈ A, e ∈ T.find (nameHash e.1)) {c : Name} {ps : List Name}
    {roots : List Expr} (hs : (roots.all fun e => e.lparamsIn ps) = true)
    (hc : entryClosed N T c ps roots = true) {φ : Name → Nat} {ls : List Level}
    (hlen : ls.length = ps.length) (hadm : (c, ls.map (Level.eval φ)) ∈ A) :
    ∀ e ∈ roots, Below (fun c vs => (c, vs) ∈ A) N φ (e.instL ps ls) := by
  intro e he
  unfold entryClosed at hc
  have hmem : (c, ls.map (Level.eval φ)) ∈ entriesFor T c ps.length := by
    have h1 := mem_entriesFor hC hadm
    rwa [List.length_map, hlen] at h1
  have hr : (roots.all (checkExpr N T (valOf ps (ls.map (Level.eval φ))))) = true :=
    List.all_eq_true.1 hc _ hmem
  have hb := checkExpr_sound hT e (List.all_eq_true.1 hr e he)
  rw [below_instL]
  exact (below_congr_of_lparamsIn (fun n hn => substVal_eq_valOf hlen n hn) e
    (List.all_eq_true.1 hs e he)).2 hb

/-- The roots of a scoped entry use only its parameters. -/
theorem roots_of_entryScoped {ps : List Name} {roots : List Expr}
    (h : entryScoped ps roots = true) : (roots.all fun e => e.lparamsIn ps) = true := by
  simp only [entryScoped, Bool.and_eq_true] at h
  exact h.2

/-- `CIBelow` from `Below` of every root at every admissible use. -/
theorem ciBelow_of_roots {adm : Name → List Nat → Prop} {N : Nat} {c : Name} {ci : ConstInfo}
    (h : ∀ (φ : Name → Nat) (ls : List Level), ls.length = ci.lparams.length →
      adm c (ls.map (Level.eval φ)) → ∀ e ∈ ciRoots ci, Below adm N φ (e.instL ci.lparams ls)) :
    CIBelow adm N c ci := by
  intro φ ls hlen hadm
  have H := h φ ls hlen hadm
  refine ⟨H _ (by simp [ciRoots]), fun v hv => H _ (mem_ciRoots_of_value hv), ?_⟩
  intro nP nM nm nI rules hk rl hrl
  exact H _ (mem_ciRoots_of_rule hk hrl)

/-- One declaration: scope, closure and uniformity give `DeclBelow`. -/
theorem declBelow_of_census {N : Nat} {A : List (Name × List Nat)} {T : HashTrie (Name × List Nat)}
    (hT : T.All (· ∈ A)) (hC : ∀ e ∈ A, e ∈ T.find (nameHash e.1)) {d : Decl}
    (hs : declScoped d = true) (hc : declClosed N T d = true) (hu : declUniform T d = true) :
    DeclBelow (fun c vs => (c, vs) ∈ A) N d := by
  cases d with
  | defn _ ci =>
    simp only [declScoped] at hs
    simp only [declClosed] at hc
    simp only [DeclBelow]
    exact ciBelow_of_roots fun φ ls hlen hadm =>
      entry_sound hT hC (roots_of_entryScoped hs) hc hlen hadm
  | thm c ci v =>
    simp only [declScoped] at hs
    simp only [declClosed] at hc
    simp only [DeclBelow]
    have H : ∀ (φ : Name → Nat) (ls : List Level), ls.length = ci.lparams.length →
        (c, ls.map (Level.eval φ)) ∈ A → ∀ e ∈ ciRoots ci ++ [v],
          Below (fun c vs => (c, vs) ∈ A) N φ (e.instL ci.lparams ls) :=
      fun φ ls hlen hadm => entry_sound hT hC (roots_of_entryScoped hs) hc hlen hadm
    refine ⟨ciBelow_of_roots fun φ ls hlen hadm e he =>
      H φ ls hlen hadm e (List.mem_append_left _ he), ?_⟩
    intro φ ls hlen hadm
    exact H φ ls hlen hadm v (by simp)
  | ind S =>
    simp only [declScoped] at hs
    simp only [declClosed] at hc
    simp only [declUniform] at hu
    simp only [DeclBelow]
    refine ⟨fun p hp => ?_, ?_⟩
    · have hs' : entryScoped p.2.lparams (ciRoots p.2) = true := List.all_eq_true.1 hs p hp
      have hc' : entryClosed N T p.1 p.2.lparams (ciRoots p.2) = true :=
        List.all_eq_true.1 hc p hp
      exact ciBelow_of_roots fun φ ls hlen hadm =>
        entry_sound hT hC (roots_of_entryScoped hs') hc' hlen hadm
    · intro vs hvs k hk
      have hp : (S.name, vs) ∈ (T.find (nameHash S.name)).filter (fun p => decide (p.1 = S.name)) :=
        List.mem_filter.2 ⟨hC _ hvs, by simp⟩
      have h1 : (S.ctors.all fun k => trieMem T k.name vs) = true := List.all_eq_true.1 hu _ hp
      exact mem_of_trieMem hT (List.all_eq_true.1 h1 k hk)
  | hole _ _ _ =>
    simp [declScoped] at hs

/-- **Soundness of the census**: a list of declarations that passes the census is
`DeclsBelow` for the admissible set `A`. -/
theorem levelCensus_sound {N : Nat} {A : List (Name × List Nat)} {ds : List Decl}
    (h : levelCensus N A ds = true) : DeclsBelow (fun c vs => (c, vs) ∈ A) N ds := by
  simp only [levelCensus, censusScoped, censusClosed, censusUniform, Bool.and_eq_true,
    List.all_eq_true] at h
  intro d hd
  exact declBelow_of_census (all_censusTrie A) (fun _ he => mem_find_censusTrie he)
    (h.1.1 d hd) (h.1.2 d hd) (h.2 d hd)

/-- The census also gives distinct level parameters for every stored constant. -/
theorem levelCensus_lparams_nodup {N : Nat} {A : List (Name × List Nat)} {ds : List Decl}
    (h : levelCensus N A ds = true) : ∀ d ∈ ds, ∀ p ∈ d.stores, p.2.lparams.Nodup := by
  simp only [levelCensus, censusScoped, Bool.and_eq_true, List.all_eq_true] at h
  intro d hd p hp
  have hs := h.1.1 d hd
  cases d with
  | defn c ci =>
    simp [Decl.stores, Decl.apply, Env.add, Env.empty] at hp
    subst hp
    simp only [declScoped, entryScoped, Bool.and_eq_true] at hs
    exact nodupB_sound hs.1
  | thm c ci v =>
    simp [Decl.stores, Decl.apply, Env.add, Env.empty] at hp
    subst hp
    simp only [declScoped, entryScoped, Bool.and_eq_true] at hs
    exact nodupB_sound hs.1
  | ind S =>
    simp only [declScoped] at hs
    have h' : entryScoped p.2.lparams (ciRoots p.2) = true := List.all_eq_true.1 hs p hp
    simp only [entryScoped, Bool.and_eq_true] at h'
    exact nodupB_sound h'.1
  | hole _ _ _ =>
    simp [declScoped] at hs

/-- **Coverage**: every constant the declarations store has an admissible valuation of its
parameter count. -/
theorem censusCovers_sound {A : List (Name × List Nat)} {ds : List Decl}
    (h : censusCovers A ds = true) : ∀ d ∈ ds, ∀ p ∈ d.stores,
      ∃ vs : List Nat, vs.length = p.2.lparams.length ∧ (p.1, vs) ∈ A := by
  intro d hd p hp
  unfold censusCovers at h
  have h1 : (d.stores.all fun p => ((censusTrie A).find (nameHash p.1)).any fun q =>
      decide (q.2.length = p.2.lparams.length) && decide (q.1 = p.1)) = true :=
    List.all_eq_true.1 h d hd
  have h2 : (((censusTrie A).find (nameHash p.1)).any fun q =>
      decide (q.2.length = p.2.lparams.length) && decide (q.1 = p.1)) = true :=
    List.all_eq_true.1 h1 p hp
  obtain ⟨⟨a, ws⟩, hq, hb⟩ := List.any_eq_true.1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  refine ⟨ws, hb.1, ?_⟩
  rw [← hb.2]
  exact HashTrie.all_find _ _ (all_censusTrie A) _ hq

end BoundedFragment
