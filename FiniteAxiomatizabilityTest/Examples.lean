/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FiniteAxiomatizability

/-! Worked examples. -/

namespace FiniteAxiomatizabilityTest

open FirstOrder Language Theory Set Cardinal FiniteAxiomatizability
open FiniteAxiomatizability.Group

/-! ### Independence by two models -/

/-- The commutative law is independent of the axioms of groups. The models are the integers and the
permutations of three elements. -/
example : Independent groupTheory commSentence := by
  have hT : ∀ (G : Type) [Group G], (letI := groupStructure G; G ⊨ commSentence) ↔
      ∀ x y : G, x * y = y * x := fun G _ => by
    let _ := groupStructure G
    rw [← model_abelianTheory_iff, abelianTheory, Theory.model_insert_iff,
      and_iff_left model_groupTheory]
  let _ := groupStructure (Multiplicative ℤ)
  let _ := groupStructure (Equiv.Perm (Fin 3))
  exact independent_of_models (Multiplicative ℤ) (Equiv.Perm (Fin 3)) model_groupTheory
    model_groupTheory ((hT _).2 mul_comm) fun h => absurd ((hT _).1 h) (by decide)

/-- In every language it is independent of the empty theory whether there are two elements. -/
example (L : Language.{0, 0}) : Independent (∅ : L.Theory) (Sentence.cardGe L 2) := by
  obtain ⟨M, -, hM⟩ := exists_structure_fin.{0, 0, 0} L 1
  obtain ⟨N, -, hN⟩ := exists_structure_fin.{0, 0, 0} L 0
  refine independent_of_models M N inferInstance inferInstance ?_ ?_
  · rw [Sentence.realize_cardGe, hM]; norm_num
  · rw [Sentence.realize_cardGe, hN]; norm_num

/-- Density is independent of the axioms of linear orders: the rational numbers are dense, and the
integers are not. -/
example : Independent Language.order.linearOrderTheory Language.order.denselyOrderedSentence := by
  let _ := orderStructure ℚ
  let _ := orderStructure ℤ
  have := orderedStructure_orderStructure ℚ
  have := orderedStructure_orderStructure ℤ
  refine independent_of_models ℚ ℤ inferInstance inferInstance
    (realize_denselyOrdered_iff.2 inferInstance) fun h => ?_
  obtain ⟨x, h1, h2⟩ := (realize_denselyOrdered_iff.1 h).dense 0 1 one_pos
  lia

/-- No sentence is independent of the theory of dense linear orders without end points, which is
complete because it is countably categorical. -/
example (φ : Language.order.Sentence) : ¬ Independent Language.order.dlo φ :=
  (isComplete_iff_forall_not_independent.1 dlo_isComplete).2 φ

/-- No sentence of the empty language is independent of the infinity of the domain. -/
example (φ : Language.empty.Sentence) : ¬ Independent Language.empty.infiniteTheory φ :=
  (isComplete_iff_forall_not_independent.1 empty_infinite_Theory_isComplete).2 φ

/-- No sentence is independent of the theory of algebraically closed fields of characteristic 7. -/
example (φ : Language.ring.Sentence) : ¬ Independent (Theory.ACF 7) φ :=
  (isComplete_iff_forall_not_independent.1
    (Field.ACF_isComplete (.inl (by decide : Nat.Prime 7)))).2 φ

/-! ### Finite axiomatisability -/

/-- The theory of groups is finite. -/
example : FinitelyAxiomatizable groupTheory :=
  finitelyAxiomatizable_of_finite (by simp [groupTheory])

/-- The torsion-free groups and the torsion-free abelian groups are not finitely axiomatisable. -/
example : ¬ FinitelyAxiomatizable (torsionFree groupTheory) ∧
    ¬ FinitelyAxiomatizable (torsionFree abelianTheory) :=
  ⟨not_finitelyAxiomatizable_torsionFree_groupTheory,
    not_finitelyAxiomatizable_torsionFree_abelianTheory⟩

/-- The same holds for the divisible abelian groups. -/
example : ¬ FinitelyAxiomatizable (divisible abelianTheory) :=
  not_finitelyAxiomatizable_divisible_abelianTheory

/-- Characteristic five can be expressed with finitely many axioms, characteristic zero cannot. -/
example : FinitelyAxiomatizable (Theory.fieldOfChar 5) ∧
    ¬ FinitelyAxiomatizable (Theory.fieldOfChar 0) :=
  ⟨finitelyAxiomatizable_fieldOfChar (by norm_num), not_finitelyAxiomatizable_fieldOfChar_zero⟩

/-- The fields of characteristic zero nevertheless have an independent set of axioms. -/
example : ∃ T, IsIndependentSet T ∧ Equivalent (Theory.fieldOfChar 0) T := by
  refine exists_isIndependentSet_of_countable (finite_field.countable.union ?_)
  rw [ite_eq_left rfl]
  exact (to_countable _).image _

/-- There is no sentence that is true in exactly the infinite structures for the language of groups.
-/
example : ¬ ∃ φ : groupLanguage.Sentence, ∀ (G : Type) [groupLanguage.Structure G] [Nonempty G],
    G ⊨ φ ↔ Infinite G := not_isBasicElementary_infinite.{0, 0, 0} groupLanguage

/-- Whatever holds in all cyclic groups of prime order also holds in some infinite structure. -/
example (T : groupLanguage.Theory) (hT : HoldsInCyclicGroups T) :
    ∃ M : ModelType.{0, 0, 0} T, Infinite M := by
  refine exists_infinite_model.{0, 0, 0, 0} fun n => ?_
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n
  have : Fact p.Prime := ⟨hp⟩
  let _ := groupStructure (Multiplicative (ZMod p))
  have := hT p hp
  refine ⟨.of T (Multiplicative (ZMod p)), ?_⟩
  have h : #(Multiplicative (ZMod p)) = p :=
    (Cardinal.mk_fintype (ZMod p)).trans (by rw [ZMod.card])
  exact h ▸ (Nat.cast_le.2 hnp)

/-! ### Models -/

/-- The integers are torsion-free and not divisible. -/
example : (letI := groupStructure (Multiplicative ℤ);
    Multiplicative ℤ ⊨ torsionFree abelianTheory ∧
      ¬ Multiplicative ℤ ⊨ divisible abelianTheory) := by
  refine ⟨model_torsionFree_iff.2 ⟨model_abelianTheory_iff.2 mul_comm, fun x n hn h => ?_⟩,
    fun h => ?_⟩
  · have h1 : (n : ℤ) * x.toAdd = 0 := by
      rw [← nsmul_eq_mul, ← toAdd_pow, h, toAdd_one]
    exact Multiplicative.toAdd.injective ((mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hn))
  · obtain ⟨y, hy⟩ := (model_divisible_iff.1 h).2 (.ofAdd 1) 2 two_ne_zero
    have h1 : (2 : ℕ) • y.toAdd = 1 := by rw [← toAdd_pow, hy, toAdd_ofAdd]
    lia

/-- The rational numbers are torsion-free and divisible, so both theories have a model. -/
example : (letI := groupStructure (Multiplicative ℚ);
    Multiplicative ℚ ⊨ torsionFree abelianTheory ∧ Multiplicative ℚ ⊨ divisible abelianTheory) := by
  refine ⟨model_torsionFree_iff.2 ⟨model_abelianTheory_iff.2 mul_comm, fun x n hn h => ?_⟩,
    model_divisible_iff.2 ⟨model_abelianTheory_iff.2 mul_comm, fun x n hn => ?_⟩⟩
  · have h1 : (n : ℚ) * x.toAdd = 0 := by
      rw [← nsmul_eq_mul, ← toAdd_pow, h, toAdd_one]
    exact Multiplicative.toAdd.injective ((mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hn))
  · refine ⟨.ofAdd ((n : ℚ)⁻¹ * x.toAdd), Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_inv_cancel_left₀ (by exact_mod_cast hn)]

/-- The models of the theory of torsion-free groups are the torsion-free groups and nothing else. -/
example (G : Type) [S : groupLanguage.Structure G] (h : G ⊨ torsionFree groupTheory) :
    ∃ g : Group G, @groupStructure G g = S ∧ ∀ (x : G) (n : ℕ), n ≠ 0 → x ^ n = 1 → x = 1 := by
  have : G ⊨ groupTheory := h.mono subset_union_left
  obtain ⟨g, rfl⟩ := exists_group_of_model G
  exact ⟨g, rfl, (model_torsionFree_iff.1 h).2⟩

/-- The cyclic group of order five has torsion. -/
example : (letI := groupStructure (Multiplicative (ZMod 5));
    ¬ Multiplicative (ZMod 5) ⊨ torsionFree groupTheory) := fun h =>
  absurd ((model_torsionFree_iff.1 h).2 (.ofAdd 1) 5 (by norm_num) (by decide)) (by decide)

/-! ### Graphs -/

/-- An edge is bipartite, and a triangle is not. -/
example : (letI := (⊤ : SimpleGraph (Fin 2)).structure; Fin 2 ⊨ Graph.bipartite) ∧
    ¬ (letI := (⊤ : SimpleGraph (Fin 3)).structure; Fin 3 ⊨ Graph.bipartite) := by
  rw [Graph.model_bipartite_iff, Graph.model_bipartite_iff]
  refine ⟨⟨SimpleGraph.Coloring.mk id fun h => h⟩, fun h => ?_⟩
  obtain ⟨c⟩ := h
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by decide)
  exact c.valid hxy he

/-- The cycle of length five has no closed walk of length one or three, but one of length five. So
the first two axioms for bipartite graphs hold in it, and the third one fails. -/
example : (letI := (SimpleGraph.cycleGraph 5).structure;
    Fin 5 ⊨ Graph.noOddWalk 0 ∧ Fin 5 ⊨ Graph.noOddWalk 1 ∧ ¬ Fin 5 ⊨ Graph.noOddWalk 2) := by
  have h : ∀ n < 2, (letI := (SimpleGraph.cycleGraph 5).structure; Fin 5 ⊨ Graph.noOddWalk n) :=
    fun n hn => Graph.realize_noOddWalk.2 fun x p hp => by
      have := Graph.le_length_of_odd p ⟨n, hp⟩
      lia
  refine ⟨h 0 (by lia), h 1 (by lia), fun h' => ?_⟩
  have hadj : ∀ x : Fin 5, (SimpleGraph.cycleGraph 5).Adj x (x + 1) := by
    intro x; rw [SimpleGraph.cycleGraph_adj]; revert x; decide
  exact Graph.realize_noOddWalk.1 h' 0
    (.cons (hadj 0) (.cons (hadj 1) (.cons (hadj 2) (.cons (hadj 3) (.cons (hadj 4) .nil))))) rfl

end FiniteAxiomatizabilityTest
