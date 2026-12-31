/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FiniteAxiomatizability

/-! Every definition has instances and counterexamples, and the hypotheses of the main theorems are
satisfiable and needed. -/

namespace FiniteAxiomatizabilityTest.Sanity

open FirstOrder Language Theory Set Cardinal FiniteAxiomatizability
open FiniteAxiomatizability.Group

/-! ### Equivalence and independence -/

variable {L : Language.{0, 0}}

/-- Having three elements entails having two, and not conversely. -/
example : Entails ({Sentence.cardGe L 3} : L.Theory) {Sentence.cardGe L 2} ∧
    ¬ Entails ({Sentence.cardGe L 2} : L.Theory) {Sentence.cardGe L 3} := by
  constructor
  · refine entails_iff.2 fun M => Theory.model_singleton_iff.2 ?_
    have h := Theory.model_singleton_iff.1 M.is_model
    rw [Sentence.realize_cardGe] at h ⊢
    exact (by norm_num : ((2 : ℕ) : Cardinal) ≤ (3 : ℕ)).trans h
  · intro h
    obtain ⟨M, -, hM⟩ := exists_structure_fin.{0, 0, 0} L 1
    have h1 := h.model M (Theory.model_singleton_iff.2 (by
      rw [Sentence.realize_cardGe, hM]; norm_num))
    rw [Theory.model_singleton_iff, Sentence.realize_cardGe, hM] at h1
    norm_num at h1

/-- A member of a theory is not independent of it, and neither is its negation. -/
example (T : L.Theory) (φ : L.Sentence) (h : φ ∈ T) :
    ¬ Independent T φ ∧ ¬ Independent T φ.not := by
  have h1 : ¬ Independent T φ := fun h' => h'.1 (models_sentence_of_mem h)
  refine ⟨h1, fun h' => h'.2 (models_sentence_iff.2 fun M => ?_)⟩
  rw [Sentence.realize_not, Sentence.realize_not, not_not]
  exact (inferInstance : M ⊨ T).realize_of_mem φ h

/-- Of an unsatisfiable theory nothing is independent. -/
example (φ : L.Sentence) : ¬ Independent ({⊥} : L.Theory) φ := fun h => by
  obtain ⟨⟨M, -⟩, -⟩ := independent_iff_exists_models.1 h
  exact Theory.model_singleton_iff.1 M.is_model

/-- The axioms "two elements" and "three elements" are not independent of each other. -/
example : ¬ IsIndependentSet ({Sentence.cardGe L 2, Sentence.cardGe L 3} : L.Theory) := fun h => by
  refine h (Sentence.cardGe L 2) (.inl rfl) (models_sentence_iff.2 fun M => ?_)
  obtain ⟨N, -, hN⟩ := exists_structure_fin.{0, 0, 0} L 1
  have hne : Sentence.cardGe L 3 ≠ Sentence.cardGe L 2 := fun he => by
    have h1 : N ⊨ Sentence.cardGe L 2 := by rw [Sentence.realize_cardGe, hN]; norm_num
    rw [← he, Sentence.realize_cardGe, hN] at h1
    norm_num at h1
  have h2 := M.is_model.realize_of_mem (Sentence.cardGe L 3) ⟨.inr rfl, hne⟩
  rw [Sentence.realize_cardGe] at h2 ⊢
  exact (by norm_num : ((2 : ℕ) : Cardinal) ≤ (3 : ℕ)).trans h2

/-- A single axiom that is not true everywhere is an independent set. -/
example : IsIndependentSet ({Sentence.cardGe L 2} : L.Theory) := by
  rintro _ rfl h
  obtain ⟨M, -, hM⟩ := exists_structure_fin.{0, 0, 0} L 0
  have h1 := (entails_iff.2 fun N : ModelType.{0, 0, 0} (∅ : L.Theory) =>
    (Theory.model_iff _).2 fun φ hφ => (hφ.2 hφ.1).elim :
      Entails ∅ ({Sentence.cardGe L 2} \ {Sentence.cardGe L 2})).models h
  have h2 := h1.realize_sentence M
  rw [Sentence.realize_cardGe, hM] at h2
  norm_num at h2

/-! ### Finite axiomatisability -/

/-- An infinite set of sentences can be equivalent to a finite one, here because it is
contradictory. -/
example : FinitelyAxiomatizable (insert ⊥ L.infiniteTheory) := by
  refine ⟨{⊥}, finite_singleton _, equivalent_iff.2 fun M _ _ => ?_⟩
  rw [Theory.model_insert_iff, Theory.model_singleton_iff]
  exact and_iff_left_of_imp fun h => h.elim

/-- The property of having at most two elements is basic elementary, so for bounded size there is no
obstacle. -/
example : IsBasicElementary (L := L) fun (M : Type) _ => #M ≤ 2 := by
  refine ⟨(Sentence.cardGe L 3).not, fun M _ _ => ?_⟩
  rw [Sentence.realize_not, Sentence.realize_cardGe, not_le]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := lt_aleph0.1 (h.trans natCast_lt_aleph0)
    rw [hn, Nat.cast_lt] at h
    rw [hn]
    exact_mod_cast Nat.lt_succ_iff.1 h
  · intro h
    exact h.trans_lt (by norm_num)

/-- The hypothesis of arbitrarily large models is needed: this theory has a model with two elements
and no infinite one. -/
example : ¬ ∃ M : ModelType.{0, 0, 0} ({(Sentence.cardGe L 3).not} : L.Theory), Infinite M := by
  rintro ⟨M, hM⟩
  have h := Theory.model_singleton_iff.1 M.is_model
  rw [Sentence.realize_not, Sentence.realize_cardGe] at h
  exact h (natCast_le_aleph0.trans (aleph0_le_mk M))

/-- The infinite structures are elementary but not basic elementary, so the two notions differ. -/
example : IsElementary (L := L) (fun (M : Type) _ => Infinite M) ∧
    ¬ IsBasicElementary (L := L) fun (M : Type) _ => Infinite M :=
  ⟨isElementary_infinite L, not_isBasicElementary_infinite.{0, 0, 0} L⟩

/-! ### Orders -/

/-- The formula `x < y` in the natural numbers. -/
example : (letI := orderStructure ℕ; relOf ltFormula ℕ 2 3 ∧ ¬ relOf ltFormula ℕ 3 3) := by
  let _ := orderStructure ℕ
  have := orderedStructure_orderStructure ℕ
  rw [relOf_ltFormula, relOf_ltFormula]
  decide

/-- The two classes of orders that cannot be described are not trivial: the natural numbers are
well-ordered and the integers are not. -/
example : WellFoundedLT ℕ ∧ ¬ WellFoundedLT ℤ := by
  refine ⟨inferInstance, fun h => ?_⟩
  obtain ⟨m, -, hm⟩ := h.has_min univ ⟨0, trivial⟩
  exact hm (m - 1) trivial (show m - 1 < m by lia)

/-- The integers and the rational numbers do not satisfy the same sentences. -/
example : ¬ @ElementarilyEquivalent Language.order ℤ ℚ (orderStructure ℤ) (orderStructure ℚ) := by
  let _ := orderStructure ℚ
  let _ := orderStructure ℤ
  have := orderedStructure_orderStructure ℚ
  have := orderedStructure_orderStructure ℤ
  intro h
  have h1 : ℤ ⊨ Language.order.denselyOrderedSentence :=
    (h.realize_sentence _).2 (realize_denselyOrdered_iff.2 inferInstance)
  obtain ⟨x, h2, h3⟩ := (realize_denselyOrdered_iff.1 h1).dense 0 1 one_pos
  lia

/-! ### Groups -/

/-- The terms have the expected values: `(x * y)⁻¹` for the permutations `(0 1)` and `(1 2)`, and
the third power of `2` in the additive group of the integers. -/
example : (letI := groupStructure (Equiv.Perm (Fin 3));
    (invTerm (mulTerm (Term.var 0) (Term.var 1)) : groupLanguage.Term (Fin 2)).realize
      ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2]) = Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 := by
  simp

example : (letI := groupStructure (Multiplicative ℤ);
    (powTerm (Term.var ()) 3 : groupLanguage.Term Unit).realize
      fun _ => (.ofAdd 2 : Multiplicative ℤ)) = .ofAdd 6 := by
  simp only [realize_powTerm]; rfl

/-- A structure that is no group: all products are equal, but there are two elements. -/
example : ¬ (letI : groupLanguage.Structure Bool :=
    { funMap := fun _ _ => true, RelMap := fun r => r.elim }; Bool ⊨ groupTheory) := by
  intro h
  let _ : groupLanguage.Structure Bool := { funMap := fun _ _ => true, RelMap := fun r => r.elim }
  have h1 : Bool ⊨ oneMulSentence := h.realize_of_mem _ (by simp [groupTheory])
  have h2 := h1 false
  exact Bool.noConfusion (h2 : true = false)

/-- The cyclic groups of prime order satisfy the axioms of groups. They do not satisfy the axioms
for divisible groups, because `1` is not twice an element modulo 2. -/
example : HoldsInCyclicGroups groupTheory ∧ ¬ HoldsInCyclicGroups (divisible groupTheory) := by
  refine ⟨holdsInCyclicGroups_groupTheory, fun h => ?_⟩
  obtain ⟨y, hy⟩ := (model_divisible_iff.1 (h 2 Nat.prime_two)).2 (.ofAdd 1) 2 two_ne_zero
  revert y; decide

/-- Torsion groups and other groups. -/
example : IsMulTorsion (Multiplicative (ZMod 5)) ∧ ¬ IsMulTorsion (Multiplicative ℤ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · exact fun x => isOfFinOrder_iff_pow_eq_one.2 ⟨5, by norm_num, pow_prime_eq_one x⟩
  · intro h
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (h (.ofAdd 1))
    have h2 : (n : ℕ) • (1 : ℤ) = 0 := by
      have := congrArg Multiplicative.toAdd h1
      rwa [toAdd_pow, toAdd_ofAdd, toAdd_one] at this
    simp at h2
    lia

/-! ### Graphs -/

/-- Walks of length one are edges. -/
example {V : Type} (G : SimpleGraph V) (x y : V) :
    (letI := G.structure; (Graph.walkFormula 1).Realize ![x, y]) ↔ G.Adj x y := by
  rw [Graph.realize_walkFormula]
  constructor
  · rintro ⟨p, hp⟩; exact SimpleGraph.Walk.adj_of_length_eq_one hp
  · intro h; exact ⟨h.toWalk, rfl⟩

/-- Connected graphs and other graphs. -/
example : (⊤ : SimpleGraph (Fin 2)).Connected ∧ ¬ (⊥ : SimpleGraph (Fin 2)).Connected := by
  refine ⟨SimpleGraph.connected_top, fun h => ?_⟩
  obtain ⟨p⟩ := h.preconnected 0 1
  cases p with
  | cons h _ => exact h

/-- The bound for the walks in a path is attained. -/
example : ∃ p : (SimpleGraph.pathGraph 3).Walk 0 2, p.length = 2 := by
  have h1 : (SimpleGraph.pathGraph 3).Adj 0 1 := by rw [SimpleGraph.pathGraph_adj]; decide
  have h2 : (SimpleGraph.pathGraph 3).Adj 1 2 := by rw [SimpleGraph.pathGraph_adj]; decide
  exact ⟨.cons h1 (.cons h2 .nil), rfl⟩

end FiniteAxiomatizabilityTest.Sanity
