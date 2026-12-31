/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FiniteAxiomatizability.Axiomatizable
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.ModelTheory.Order

/-!
# Groups

Mathlib has a first-order language of rings and none of groups, so this file starts with one. Its
symbols are the unit, the inverse and the product. Then it looks at three properties that speak of
all powers of an element.

* The torsion-free groups are axiomatised by a sequence of sentences, but not by finitely many.
* The same holds for the divisible groups. Here a group is divisible if each element has an `n`-th
  root for each `n > 0`.
* The torsion groups are not axiomatised by any theory.

The witnesses are the cyclic groups of prime order. They are commutative, so the first two results
also hold for abelian groups.

## Main results

* `model_torsionFree_iff`, `not_finitelyAxiomatizable_torsionFree`
* `model_divisible_iff`, `not_finitelyAxiomatizable_divisible`
* the cases of all groups and of the abelian groups, with `groupTheory` or `abelianTheory` at the
  end of the name
* `not_exists_theory_torsion`

## References

* W. Hodges, *Model Theory*, Cambridge University Press, 1993
* D. Marker, *Model Theory: An Introduction*, Springer, 2002
-/

@[expose] public section

universe u

namespace FiniteAxiomatizability

open FirstOrder Language Theory Set

/-- The function symbols of the language of groups. -/
inductive GroupFunc : ℕ → Type
  /-- The unit. -/
  | one : GroupFunc 0
  /-- The inverse. -/
  | inv : GroupFunc 1
  /-- The product. -/
  | mul : GroupFunc 2

/-- The first-order language of groups. -/
def groupLanguage : Language := ⟨GroupFunc, fun _ => Empty⟩

namespace Group

open Structure

variable {α : Type u} {G : Type*}

/-- The term for the unit. -/
def oneTerm : groupLanguage.Term α := Constants.term (L := groupLanguage) GroupFunc.one

/-- The term for the inverse. -/
def invTerm (t : groupLanguage.Term α) : groupLanguage.Term α :=
  Functions.apply₁ (L := groupLanguage) GroupFunc.inv t

/-- The term for the product. -/
def mulTerm (s t : groupLanguage.Term α) : groupLanguage.Term α :=
  Functions.apply₂ (L := groupLanguage) GroupFunc.mul s t

/-- The term for the powers of an element. -/
def powTerm (t : groupLanguage.Term α) : ℕ → groupLanguage.Term α
  | 0 => oneTerm
  | n + 1 => mulTerm (powTerm t n) t

/-- Every group is a structure for the language of groups. -/
@[instance_reducible]
def groupStructure (G : Type*) [Group G] : groupLanguage.Structure G where
  funMap
    | .one, _ => 1
    | .inv, x => (x 0)⁻¹
    | .mul, x => x 0 * x 1
  RelMap r := nomatch r

section Realize

variable [Group G]

attribute [local instance] groupStructure

@[simp]
theorem realize_oneTerm (v : α → G) : (oneTerm (α := α)).realize v = 1 := rfl

@[simp]
theorem realize_invTerm (t : groupLanguage.Term α) (v : α → G) :
    (invTerm t).realize v = (t.realize v)⁻¹ := rfl

@[simp]
theorem realize_mulTerm (s t : groupLanguage.Term α) (v : α → G) :
    (mulTerm s t).realize v = s.realize v * t.realize v := rfl

@[simp]
theorem realize_powTerm (t : groupLanguage.Term α) (n : ℕ) (v : α → G) :
    (powTerm t n).realize v = t.realize v ^ n := by
  induction n with
  | zero => simp [powTerm]
  | succ n ih => rw [powTerm, realize_mulTerm, ih, pow_succ]

end Realize

/-! ### The theory of groups -/

/-- The product is associative. -/
def assocSentence : groupLanguage.Sentence :=
  ∀' ∀' ∀' (mulTerm (mulTerm (&0) (&1)) (&2) =' mulTerm (&0) (mulTerm (&1) (&2)))

/-- The unit is neutral on the left. -/
def oneMulSentence : groupLanguage.Sentence := ∀' (mulTerm oneTerm (&0) =' &0)

/-- The inverse is an inverse on the left. -/
def invMulSentence : groupLanguage.Sentence := ∀' (mulTerm (invTerm (&0)) (&0) =' oneTerm)

/-- The product is commutative. -/
def commSentence : groupLanguage.Sentence := ∀' ∀' (mulTerm (&0) (&1) =' mulTerm (&1) (&0))

/-- The theory of groups. -/
def groupTheory : groupLanguage.Theory := {assocSentence, oneMulSentence, invMulSentence}

/-- The theory of abelian groups. -/
def abelianTheory : groupLanguage.Theory := insert commSentence groupTheory

/-- Every group is a model of the theory of groups. -/
theorem model_groupTheory [Group G] : (letI := groupStructure G; G ⊨ groupTheory) := by
  let _ := groupStructure G
  simp only [groupTheory, Theory.model_insert_iff, Theory.model_singleton_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Sentence.Realize, Formula.Realize, assocSentence, oneMulSentence, invMulSentence,
      Fin.snoc, mul_assoc]

/-- A group is a model of the theory of abelian groups iff its multiplication is commutative. -/
theorem model_abelianTheory_iff [Group G] :
    (letI := groupStructure G; G ⊨ abelianTheory) ↔ ∀ x y : G, x * y = y * x := by
  let _ := groupStructure G
  rw [abelianTheory, Theory.model_insert_iff, and_iff_left model_groupTheory]
  simp [Sentence.Realize, Formula.Realize, commSentence, Fin.snoc]

/-- Every model of the theory of groups is a group, with the given structure. -/
theorem exists_group_of_model (G : Type*) [S : groupLanguage.Structure G] [h : G ⊨ groupTheory] :
    ∃ g : Group G, @groupStructure G g = S := by
  simp only [groupTheory, Theory.model_insert_iff, Theory.model_singleton_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  let _ : Mul G := ⟨fun x y => funMap (L := groupLanguage) GroupFunc.mul ![x, y]⟩
  let _ : One G := ⟨funMap (L := groupLanguage) GroupFunc.one ![]⟩
  let _ : Inv G := ⟨fun x => funMap (L := groupLanguage) GroupFunc.inv ![x]⟩
  have hmul : ∀ {α : Type} (s t : groupLanguage.Term α) (v : α → G),
      (mulTerm s t).realize v = s.realize v * t.realize v := fun _ _ _ =>
    Term.realize_functions_apply₂
  have hinv : ∀ {α : Type} (t : groupLanguage.Term α) (v : α → G),
      (invTerm t).realize v = (t.realize v)⁻¹ := fun t v => Term.realize_functions_apply₁
  have hone : ∀ {α : Type} (v : α → G), (oneTerm (α := α)).realize v = 1 := fun v =>
    congrArg (funMap (L := groupLanguage) GroupFunc.one) (Subsingleton.elim _ _)
  simp [Sentence.Realize, Formula.Realize, assocSentence, hmul, Fin.snoc] at h1
  simp [Sentence.Realize, Formula.Realize, oneMulSentence, hmul, hone, Fin.snoc] at h2
  simp [Sentence.Realize, Formula.Realize, invMulSentence, hmul, hinv, hone, Fin.snoc] at h3
  let g : Group G := _root_.Group.ofLeftAxioms h1 h2 h3
  refine ⟨g, ?_⟩
  ext n f x
  · cases f with
    | one => exact congrArg (@funMap _ _ S 0 GroupFunc.one) (Subsingleton.elim _ _)
    | inv => exact congrArg (@funMap _ _ S 1 GroupFunc.inv) (funext fun i => by fin_cases i; rfl)
    | mul => exact congrArg (@funMap _ _ S 2 GroupFunc.mul) (funext fun i => by fin_cases i <;> rfl)
  · exact f.elim

/-! ### Torsion-free and divisible groups -/

/-- Only the unit has the power with exponent `n + 1` equal to the unit. -/
def torsionFreeSentence (n : ℕ) : groupLanguage.Sentence :=
  ∀' ((powTerm (&0) (n + 1) =' oneTerm).imp (&0 =' oneTerm))

/-- Every element has a root with exponent `n + 1`. -/
def divisibleSentence (n : ℕ) : groupLanguage.Sentence :=
  ∀' ∃' (powTerm (&1) (n + 1) =' &0)

/-- The sentence number `n` says that only 1 has the power `n + 1` equal to 1. -/
theorem realize_torsionFreeSentence [Group G] {n : ℕ} :
    (letI := groupStructure G; G ⊨ torsionFreeSentence n) ↔ ∀ x : G, x ^ (n + 1) = 1 → x = 1 := by
  let _ := groupStructure G
  simp [Sentence.Realize, Formula.Realize, torsionFreeSentence, Fin.snoc]

/-- The sentence number `n` says that everything is a power with the exponent `n + 1`. -/
theorem realize_divisibleSentence [Group G] {n : ℕ} :
    (letI := groupStructure G; G ⊨ divisibleSentence n) ↔ ∀ x : G, ∃ y : G, y ^ (n + 1) = x := by
  let _ := groupStructure G
  simp [Sentence.Realize, Formula.Realize, divisibleSentence, Fin.snoc]

/-- The torsion-free models of a theory in the language of groups. -/
def torsionFree (T : groupLanguage.Theory) : groupLanguage.Theory := T ∪ range torsionFreeSentence

/-- The divisible models of a theory in the language of groups. -/
def divisible (T : groupLanguage.Theory) : groupLanguage.Theory := T ∪ range divisibleSentence

variable {T : groupLanguage.Theory}

/-- A group is a model of `torsionFree T` iff it is a model of `T` and only 1 has a power equal to
1, except for the power 0. -/
theorem model_torsionFree_iff [Group G] : (letI := groupStructure G; G ⊨ torsionFree T) ↔
    (letI := groupStructure G; G ⊨ T) ∧ ∀ (x : G) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1 := by
  let _ := groupStructure G
  rw [torsionFree, Theory.model_union_iff, Theory.model_iff (range _), forall_mem_range]
  simp only [realize_torsionFreeSentence]
  refine and_congr_right fun _ => ⟨fun h x n hn => ?_, fun h n x => h x _ n.succ_ne_zero⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact h m x

/-- A group is a model of `divisible T` iff it is a model of `T` and every element has an `n`-th
root for each `n ≠ 0`. -/
theorem model_divisible_iff [Group G] : (letI := groupStructure G; G ⊨ divisible T) ↔
    (letI := groupStructure G; G ⊨ T) ∧ ∀ (x : G) (n : ℕ), n ≠ 0 → ∃ y : G, y ^ n = x := by
  let _ := groupStructure G
  rw [divisible, Theory.model_union_iff, Theory.model_iff (range _), forall_mem_range]
  simp only [realize_divisibleSentence]
  refine and_congr_right fun _ => ⟨fun h x n hn => ?_, fun h n x => h x _ n.succ_ne_zero⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact h m x

/-! ### Cyclic groups of prime order -/

section Cyclic

variable {p : ℕ} [hp : Fact p.Prime]

theorem natCast_ne_zero {n : ℕ} (h0 : n ≠ 0) (hn : n < p) : (n : ZMod p) ≠ 0 := fun h =>
  h0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff n p).1 h) hn)

/-- In a cyclic group of prime order `p` only the unit has a positive power with exponent below `p`
that is the unit. -/
theorem eq_one_of_pow_eq_one {n : ℕ} (h0 : n ≠ 0) (hn : n < p) (x : Multiplicative (ZMod p))
    (h : x ^ n = 1) : x = 1 := by
  have h1 : (n : ZMod p) * x.toAdd = 0 := by
    rw [← nsmul_eq_mul, ← toAdd_pow, h, toAdd_one]
  exact Multiplicative.toAdd.injective
    ((mul_eq_zero.1 h1).resolve_left (natCast_ne_zero h0 hn))

/-- In a cyclic group of prime order `p` there are roots for all positive exponents below `p`. -/
theorem exists_pow_eq {n : ℕ} (h0 : n ≠ 0) (hn : n < p) (x : Multiplicative (ZMod p)) :
    ∃ y, y ^ n = x := by
  refine ⟨.ofAdd ((n : ZMod p)⁻¹ * x.toAdd), Multiplicative.toAdd.injective ?_⟩
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_inv_cancel_left₀ (natCast_ne_zero h0 hn)]

theorem pow_prime_eq_one (x : Multiplicative (ZMod p)) : x ^ p = 1 :=
  Multiplicative.toAdd.injective <| by
    rw [toAdd_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]; rfl

theorem ofAdd_one_ne_one : (.ofAdd 1 : Multiplicative (ZMod p)) ≠ 1 := fun h =>
  one_ne_zero (α := ZMod p) (congrArg Multiplicative.toAdd h)

end Cyclic

/-- The theory holds in all cyclic groups of prime order. This is an auxiliary condition, no
standard notion. It says for which theories `T` the proofs below work, and it holds for the theory
of groups and for the theory of abelian groups. -/
def HoldsInCyclicGroups (T : groupLanguage.Theory) : Prop :=
  ∀ p, p.Prime → (letI := groupStructure (Multiplicative (ZMod p)); Multiplicative (ZMod p) ⊨ T)

/-- The cyclic groups of prime order are models of the theory of groups. -/
theorem holdsInCyclicGroups_groupTheory : HoldsInCyclicGroups groupTheory :=
  fun _ _ => model_groupTheory

/-- The cyclic groups of prime order are models of the theory of abelian groups. -/
theorem holdsInCyclicGroups_abelianTheory : HoldsInCyclicGroups abelianTheory :=
  fun _ _ => model_abelianTheory_iff.2 mul_comm

/-- If `T` holds in the cyclic groups of prime order, then the torsion-free models of `T` are not
finitely axiomatisable. -/
theorem not_finitelyAxiomatizable_torsionFree (hT : HoldsInCyclicGroups T) :
    ¬ FinitelyAxiomatizable (torsionFree T) := by
  refine not_finitelyAxiomatizable_union_range.{0, 0, 0} fun n => ?_
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
  have : Fact p.Prime := ⟨hp⟩
  let _ := groupStructure (Multiplicative (ZMod p))
  have : Multiplicative (ZMod p) ⊨ T := hT p hp
  refine ⟨.of T (Multiplicative (ZMod p)), fun k hk => ?_, p - 1, fun h => ?_⟩
  · exact (realize_torsionFreeSentence (G := Multiplicative (ZMod p))).2
      (eq_one_of_pow_eq_one k.succ_ne_zero (by lia))
  · refine ofAdd_one_ne_one (p := p)
      ((realize_torsionFreeSentence (G := Multiplicative (ZMod p))).1 h _ ?_)
    rw [Nat.sub_add_cancel hp.one_le]
    exact pow_prime_eq_one _

/-- The torsion-free groups are not finitely axiomatisable. -/
theorem not_finitelyAxiomatizable_torsionFree_groupTheory :
    ¬ FinitelyAxiomatizable (torsionFree groupTheory) :=
  not_finitelyAxiomatizable_torsionFree holdsInCyclicGroups_groupTheory

/-- The torsion-free abelian groups are not finitely axiomatisable. -/
theorem not_finitelyAxiomatizable_torsionFree_abelianTheory :
    ¬ FinitelyAxiomatizable (torsionFree abelianTheory) :=
  not_finitelyAxiomatizable_torsionFree holdsInCyclicGroups_abelianTheory

/-- If `T` holds in the cyclic groups of prime order, then the divisible models of `T` are not
finitely axiomatisable. -/
theorem not_finitelyAxiomatizable_divisible (hT : HoldsInCyclicGroups T) :
    ¬ FinitelyAxiomatizable (divisible T) := by
  refine not_finitelyAxiomatizable_union_range.{0, 0, 0} fun n => ?_
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
  have : Fact p.Prime := ⟨hp⟩
  let _ := groupStructure (Multiplicative (ZMod p))
  have : Multiplicative (ZMod p) ⊨ T := hT p hp
  refine ⟨.of T (Multiplicative (ZMod p)), fun k hk => ?_, p - 1, fun h => ?_⟩
  · exact (realize_divisibleSentence (G := Multiplicative (ZMod p))).2
      (exists_pow_eq k.succ_ne_zero (by lia))
  · obtain ⟨y, hy⟩ :=
      (realize_divisibleSentence (G := Multiplicative (ZMod p))).1 h (.ofAdd 1)
    rw [Nat.sub_add_cancel hp.one_le, pow_prime_eq_one] at hy
    exact ofAdd_one_ne_one hy.symm

/-- The groups in which each element has all roots are not finitely axiomatisable. -/
theorem not_finitelyAxiomatizable_divisible_groupTheory :
    ¬ FinitelyAxiomatizable (divisible groupTheory) :=
  not_finitelyAxiomatizable_divisible holdsInCyclicGroups_groupTheory

/-- The divisible abelian groups are not finitely axiomatisable. -/
theorem not_finitelyAxiomatizable_divisible_abelianTheory :
    ¬ FinitelyAxiomatizable (divisible abelianTheory) :=
  not_finitelyAxiomatizable_divisible holdsInCyclicGroups_abelianTheory

/-! ### Torsion groups -/

/-- Among the groups, the torsion groups cannot be described by a first-order theory in the language
of groups. -/
theorem not_exists_theory_torsion : ¬ ∃ T : groupLanguage.Theory,
    ∀ (G : Type) [Group G], (letI := groupStructure G; G ⊨ T) ↔ IsMulTorsion G := by
  classical
  rintro ⟨T, hT⟩
  -- The formulas say that no positive power of the variable is the unit.
  let ψ : ℕ → groupLanguage.Formula Unit := fun n =>
    ((powTerm (Term.var ()) (n + 1)).equal oneTerm).not
  have hψ : ∀ {G : Type} [Group G] (n : ℕ) (x : Unit → G),
      (letI := groupStructure G; (ψ n).Realize x) ↔ x () ^ (n + 1) ≠ 1 := fun {G} _ n x => by
    let _ := groupStructure G
    simp [ψ]
  obtain ⟨⟨M⟩, x, hx⟩ := exists_model.{0, 0, 0, 0, 0} (T := T ∪ groupTheory) (p := range ψ)
    fun s hs => by
      have hex : ∀ φ ∈ s, ∃ n, ψ n = φ := fun φ hφ => hs hφ
      choose! g hg using hex
      obtain ⟨n, hn⟩ := (s.finite_toSet.image g).bddAbove
      obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 2)
      have : Fact p.Prime := ⟨hp⟩
      let _ := groupStructure (Multiplicative (ZMod p))
      have : Multiplicative (ZMod p) ⊨ T ∪ groupTheory := Theory.model_union_iff.2
        ⟨(hT _).2 fun x => isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.pos, pow_prime_eq_one x⟩,
          model_groupTheory⟩
      refine ⟨.of _ (Multiplicative (ZMod p)), fun _ => (.ofAdd 1 : Multiplicative (ZMod p)),
        fun φ hφ => ?_⟩
      rw [← hg φ hφ]
      have h1 : g φ ≤ n := hn ⟨φ, hφ, rfl⟩
      have h2 : g φ + 1 < p := by lia
      exact (hψ (G := Multiplicative (ZMod p)) _ _).2 fun h =>
        ofAdd_one_ne_one (eq_one_of_pow_eq_one (Nat.succ_ne_zero _) h2 _ h)
  rename_i S hM _
  have hM' := Theory.model_union_iff.1 hM
  have := hM'.2
  obtain ⟨g, rfl⟩ := exists_group_of_model M
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 ((hT M).1 hM'.1 (x ()))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (hψ m x).1 (hx _ ⟨m, rfl⟩) h

end Group

end FiniteAxiomatizability
