/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FiniteAxiomatizability.Axiomatizable
public import Mathlib.SetTheory.Cardinal.Order

/-!
# The number of elements

What can first-order sentences say about the number of elements of a structure? For each natural
number `n` there is a sentence that says that there are at least `n` elements. So the infinite
structures of any language form an elementary class. Compactness sets the limits: a theory with
arbitrarily large finite models has an infinite one, and a theory with an infinite model has
uncountable ones.

All results hold for every language. The sentences for "at least `n` elements", the theory of the
infinite structures and the Löwenheim–Skolem theorem are from Mathlib.

## Main results

* `not_finitelyAxiomatizable_infiniteTheory`: the infinite structures are not finitely
  axiomatisable.
* `not_isElementary_finite`: no theory has exactly the finite structures as its models.
* `exists_card_le_of_forall_finite`: if all models of a theory are finite, then their sizes are
  bounded.
* `not_isElementary_countable`: no theory has exactly the countable structures as its models.

## References

* H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd edition, Springer, 1994
* D. Marker, *Model Theory: An Introduction*, Springer, 2002
-/

@[expose] public section

universe u v w w'

namespace FiniteAxiomatizability

open FirstOrder Language Theory Set Cardinal

variable {L : Language.{u, v}} {T : L.Theory}

/-- A finite set of sentences of the form "there are at least `n` elements" is satisfied by every
structure that has enough elements. -/
theorem exists_forall_realize_cardGe {s : Set L.Sentence} (hs : s.Finite)
    (h : s ⊆ L.infiniteTheory) :
    ∃ n : ℕ, ∀ (M : Type w) [L.Structure M], (n : Cardinal) ≤ #M → ∀ φ ∈ s, M ⊨ φ := by
  have hex : ∀ φ ∈ s, ∃ k, Sentence.cardGe L k = φ := fun φ hφ => h hφ
  choose! g hg using hex
  obtain ⟨n, hn⟩ := (hs.image g).bddAbove
  refine ⟨n, fun M _ hM φ hφ => ?_⟩
  rw [← hg φ hφ, Sentence.realize_cardGe]
  exact (Nat.cast_le.2 (hn ⟨φ, hφ, rfl⟩)).trans hM

/-- A theory with arbitrarily large finite models has an infinite model. -/
theorem exists_infinite_model (h : ∀ n : ℕ, ∃ M : ModelType.{u, v, w} T, (n : Cardinal) ≤ #M) :
    ∃ M : ModelType.{u, v, max u v w'} T, Infinite M := by
  have hs : (T ∪ L.infiniteTheory).IsSatisfiable := by
    refine isSatisfiable_iff_isFinitelySatisfiable.2 fun T₀ hT₀ => ?_
    obtain ⟨n, hn⟩ := exists_forall_realize_cardGe.{u, v, w}
      (s := (T₀ : Set L.Sentence) ∩ L.infiniteTheory)
      (T₀.finite_toSet.inter_of_left _) inter_subset_right
    obtain ⟨M, hM⟩ := h n
    have : M ⊨ (T₀ : L.Theory) := (Theory.model_iff _).2 fun φ hφ =>
      (hT₀ hφ).elim (fun h' => (inferInstance : M ⊨ T).realize_of_mem φ h')
        fun h' => hn M hM φ ⟨hφ, h'⟩
    exact Theory.Model.isSatisfiable M
  obtain ⟨M⟩ := exists_modelType.{u, v, w'} hs
  have hM := Theory.model_union_iff.1 M.is_model
  have := hM.1
  exact ⟨.of T M, (model_infiniteTheory_iff L).1 hM.2⟩

/-- If all models of a theory are finite, then there is a bound for the number of their elements. -/
theorem exists_card_le_of_forall_finite (h : ∀ M : ModelType.{u, v, max u v} T, Finite M) :
    ∃ n : ℕ, ∀ M : ModelType.{u, v, w} T, #M ≤ n := by
  by_contra! hcon
  obtain ⟨M, hM⟩ := exists_infinite_model.{u, v, w, max u v} fun n => (hcon n).imp fun _ => le_of_lt
  exact not_finite_iff_infinite.2 hM (h M)

section Trivial

attribute [local instance] Inhabited.trivialStructure

/-- In every language there is a structure with `n + 1` elements. -/
theorem exists_structure_fin (L : Language.{u, v}) (n : ℕ) :
    ∃ M : ModelType.{u, v, w} (∅ : L.Theory), Finite M ∧ #M = n + 1 := by
  let _ : Inhabited (ULift.{w} (Fin (n + 1))) := ⟨⟨0⟩⟩
  exact ⟨.of ∅ (ULift.{w} (Fin (n + 1))), inferInstanceAs (Finite (ULift _)), by simp⟩

/-- In every language there is a countable infinite structure. -/
theorem exists_structure_nat (L : Language.{u, v}) :
    ∃ M : ModelType.{u, v, w} (∅ : L.Theory), Infinite M ∧ Countable M := by
  let _ : Inhabited (ULift.{w} ℕ) := ⟨⟨0⟩⟩
  exact ⟨.of ∅ (ULift.{w} ℕ), inferInstanceAs (Infinite (ULift _)),
    inferInstanceAs (Countable (ULift _))⟩

end Trivial

/-- In every language the theory of the infinite structures is not finitely axiomatisable. -/
theorem not_finitelyAxiomatizable_infiniteTheory (L : Language.{u, v}) :
    ¬ FinitelyAxiomatizable L.infiniteTheory := by
  refine not_finitelyAxiomatizable.{u, v, 0} fun T₀ h1 h2 => ?_
  obtain ⟨n, hn⟩ := exists_forall_realize_cardGe.{u, v, 0} h2 h1
  obtain ⟨M, hfin, hM⟩ := exists_structure_fin.{u, v, 0} L n
  have : M ⊨ T₀ := (Theory.model_iff _).2 (hn M (by rw [hM]; exact_mod_cast n.le_succ))
  exact ⟨.of T₀ M, fun h => not_finite_iff_infinite.2 ((model_infiniteTheory_iff L).1 h) hfin⟩

/-- In every language the infinite structures form an elementary class. -/
theorem isElementary_infinite (L : Language.{u, v}) :
    IsElementary (L := L) fun (M : Type w) _ => Infinite M :=
  ⟨L.infiniteTheory, fun _ _ _ => model_infiniteTheory_iff L⟩

/-- No theory has exactly the finite structures as its models. -/
theorem not_isElementary_finite (L : Language.{u, v}) :
    ¬ IsElementary (L := L) fun (M : Type max u v w) _ => Finite M := by
  rintro ⟨T, hT⟩
  obtain ⟨M, hM⟩ := exists_infinite_model.{u, v, max u v w, w} (T := T) fun n => by
    obtain ⟨M, hfin, hM⟩ := exists_structure_fin.{u, v, max u v w} L n
    have := (hT M).2 hfin
    exact ⟨.of T M, hM ▸ (by exact_mod_cast n.le_succ)⟩
  exact not_finite_iff_infinite.2 hM ((hT M).1 inferInstance)

/-- The infinite structures do not form a basic elementary class. -/
theorem not_isBasicElementary_infinite (L : Language.{u, v}) :
    ¬ IsBasicElementary (L := L) fun (M : Type max u v w) _ => Infinite M := fun h => by
  refine not_isElementary_finite.{u, v, w} L ?_
  simpa only [not_infinite_iff_finite] using (isBasicElementary_iff.{u, v, w}.1 h).2

/-- No theory has exactly the countable structures as its models. Finite structures count as
countable. The universe contains uncountable structures, whatever `u`, `v` and `w` are. -/
theorem not_isElementary_countable (L : Language.{u, v}) :
    ¬ IsElementary (L := L) fun (M : Type max u v w) _ => Countable M := by
  rintro ⟨T, hT⟩
  obtain ⟨M, hinf, hM⟩ := exists_structure_nat.{u, v, max u v w} L
  have := (hT M).2 hM
  obtain ⟨N, hN⟩ := exists_large_model_of_infinite_model.{u, v, w, _} T (Order.succ ℵ₀) M
  have h1 : #N ≤ ℵ₀ := mk_le_aleph0_iff.2 ((hT N).1 inferInstance)
  have h2 : lift.{max u v w} (Order.succ (ℵ₀ : Cardinal.{w})) ≤ ℵ₀ := hN.trans h1
  rw [lift_le_aleph0] at h2
  exact (Order.lt_succ ℵ₀).not_ge h2

end FiniteAxiomatizability
