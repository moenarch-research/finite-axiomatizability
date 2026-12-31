/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FiniteAxiomatizability.Independence

/-!
# Finitely axiomatisable theories and elementary classes

A theory is *finitely axiomatisable* if it is equivalent to a finite one. By compactness a finite
subset of its own axioms is then enough. So a theory is not finitely axiomatisable if each finite
subset has a model that is not a model of the whole theory. This is the form in which the results of
this library are proved.

A class of structures is *elementary* if it consists of the models of a theory, and *basic
elementary* if one sentence is enough. A class is basic elementary if and only if both the class and
its complement are elementary.

The classes here contain the structures of one fixed universe. If this universe is large enough for
the language, `Type max u v w`, then nothing is lost: each satisfiable theory has a model in it, and
theories with the same models in it are equivalent (`exists_modelType`, `entails_of_forall_model`).

## Main results

* `finitelyAxiomatizable_iff_exists_subset`, `finitelyAxiomatizable_iff_exists_sentence`
* `not_finitelyAxiomatizable_iff`: the criterion with finite subsets.
* `exists_model`: compactness for formulas with free variables.
* `isBasicElementary_iff`: basic elementary classes.

## References

* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd edition, North-Holland, 1990
* W. Hodges, *Model Theory*, Cambridge University Press, 1993
-/

@[expose] public section

universe u v w w' w''

namespace FiniteAxiomatizability

open FirstOrder Language Theory Set

variable {L : Language.{u, v}} {T T' : L.Theory} {φ : L.Sentence}

/-! ### Finitely axiomatisable theories -/

/-- The theory is equivalent to a finite one. -/
def FinitelyAxiomatizable (T : L.Theory) : Prop := ∃ T' : L.Theory, T'.Finite ∧ Equivalent T T'

/-- Of two equivalent theories, one is finitely axiomatizable iff the other is. -/
theorem Equivalent.finitelyAxiomatizable_iff (h : Equivalent T T') :
    FinitelyAxiomatizable T ↔ FinitelyAxiomatizable T' :=
  exists_congr fun _ => and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩

/-- A finite theory is finitely axiomatizable. -/
theorem finitelyAxiomatizable_of_finite (h : T.Finite) : FinitelyAxiomatizable T := ⟨T, h, .refl T⟩

/-- If a finite theory follows from `T`, then it already follows from finitely many members of `T`.
-/
theorem exists_finite_entails (h : Entails T T') (hT' : T'.Finite) :
    ∃ T₀ ⊆ T, T₀.Finite ∧ Entails T₀ T' := by
  classical
  choose! F hF hF' using fun φ hφ => models_iff_finset_models.1 (h φ hφ)
  refine ⟨⋃ φ ∈ T', (F φ : Set L.Sentence), iUnion₂_subset hF,
    hT'.biUnion fun φ _ => (F φ).finite_toSet, fun φ hφ => ?_⟩
  exact (entails_of_subset (subset_biUnion_of_mem hφ)).models (hF' φ hφ)

/-- If a theory is equivalent to a finite one, then it is equivalent to a finite subset of itself.
-/
theorem finitelyAxiomatizable_iff_exists_subset :
    FinitelyAxiomatizable T ↔ ∃ T₀ ⊆ T, T₀.Finite ∧ Equivalent T T₀ := by
  constructor
  · rintro ⟨T', hT', h⟩
    obtain ⟨T₀, h1, h2, h3⟩ := exists_finite_entails h.1 hT'
    exact ⟨T₀, h1, h2, entails_of_subset h1, h3.trans h.2⟩
  · rintro ⟨T₀, -, h⟩
    exact ⟨T₀, h⟩

/-- A finite theory is equivalent to a single sentence. -/
theorem exists_sentence_of_finite (h : T.Finite) : ∃ φ : L.Sentence, Equivalent T {φ} := by
  have : Finite T := h
  refine ⟨BoundedFormula.iInf fun φ : T => (φ : L.Sentence), equivalent_iff.2 fun M _ _ => ?_⟩
  rw [Theory.model_iff, Theory.model_singleton_iff, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_iInf, Subtype.forall]
  exact Iff.rfl

/-- A theory is finitely axiomatizable iff it is equivalent to a single sentence. -/
theorem finitelyAxiomatizable_iff_exists_sentence :
    FinitelyAxiomatizable T ↔ ∃ φ : L.Sentence, Equivalent T {φ} := by
  constructor
  · rintro ⟨T', hT', h⟩
    exact (exists_sentence_of_finite hT').imp fun _ => h.trans
  · rintro ⟨φ, h⟩
    exact ⟨{φ}, finite_singleton φ, h⟩

/-- A theory is not finitely axiomatisable if and only if every finite subset of it has a model that
is not a model of the whole theory. -/
theorem not_finitelyAxiomatizable_iff : ¬ FinitelyAxiomatizable T ↔
    ∀ T₀ ⊆ T, T₀.Finite → ∃ M : ModelType.{u, v, max u v} T₀, ¬ M ⊨ T := by
  rw [finitelyAxiomatizable_iff_exists_subset]
  push Not
  refine forall₃_congr fun T₀ h _ => ?_
  rw [Equivalent, not_and, entails_iff (T := T₀), not_forall]
  exact ⟨fun h' => h' (entails_of_subset h), fun h' _ => h'⟩

/-- The direction for proofs, with models in any universe. -/
theorem not_finitelyAxiomatizable
    (h : ∀ T₀ ⊆ T, T₀.Finite → ∃ M : ModelType.{u, v, w} T₀, ¬ M ⊨ T) :
    ¬ FinitelyAxiomatizable T := by
  rw [finitelyAxiomatizable_iff_exists_subset]
  rintro ⟨T₀, h1, h2, h3⟩
  obtain ⟨M, hM⟩ := h T₀ h1 h2
  exact hM ((h3.model_iff M).2 inferInstance)

/-- A theory that consists of a part `T` and a sequence of further axioms `s n` is not finitely
axiomatisable if for each `n` some model of `T` satisfies the axioms before `n` and not all of
them. -/
theorem not_finitelyAxiomatizable_union_range {s : ℕ → L.Sentence}
    (h : ∀ n, ∃ M : ModelType.{u, v, w} T, (∀ k < n, M ⊨ s k) ∧ ∃ k, ¬ M ⊨ s k) :
    ¬ FinitelyAxiomatizable (T ∪ range s) := by
  refine not_finitelyAxiomatizable.{u, v, w} fun T₀ h1 h2 => ?_
  -- Only finitely many of the further axioms occur in the finite subset.
  have hex : ∀ φ ∈ T₀, ∃ k, φ ∈ T ∨ φ = s k := fun φ hφ =>
    (h1 hφ).elim (fun h => ⟨0, .inl h⟩) fun ⟨k, h⟩ => ⟨k, .inr h.symm⟩
  choose! g hg using hex
  obtain ⟨n, hn⟩ := (Set.Finite.image g h2).bddAbove
  obtain ⟨M, hM, k, hk⟩ := h (n + 1)
  have : M ⊨ T₀ := (Theory.model_iff T₀).2 fun φ hφ => by
    rcases hg φ hφ with h' | h'
    · exact (inferInstance : M ⊨ T).realize_of_mem φ h'
    · rw [h']
      exact hM _ (Nat.lt_succ_iff.2 (hn ⟨φ, hφ, rfl⟩))
  exact ⟨.of T₀ M, fun h' => hk (h'.realize_of_mem _ (.inr ⟨k, rfl⟩))⟩

/-! ### Compactness with free variables -/

/-- Compactness for formulas with free variables: if any finitely many formulas of the set `p` can
be satisfied together in some model of `T`, then all of them can. -/
theorem exists_model {α : Type w'} {p : Set (L.Formula α)}
    (h : ∀ s : Finset (L.Formula α), (s : Set (L.Formula α)) ⊆ p →
      ∃ (M : ModelType.{u, v, w} T) (x : α → M), ∀ φ ∈ s, φ.Realize x) :
    ∃ (M : ModelType.{u, v, max u v w' w''} T) (x : α → M), ∀ φ ∈ p, φ.Realize x := by
  classical
  -- The variables become constants.
  let T' : L[[α]].Theory := (L.lhomWithConstants α).onTheory T ∪ Formula.equivSentence '' p
  have hT' : T'.IsSatisfiable := by
    refine isSatisfiable_iff_isFinitelySatisfiable.2 fun T₀ hT₀ => ?_
    obtain ⟨M, x, hx⟩ := h ((T₀.image Formula.equivSentence.symm).filter (· ∈ p)) (by
      intro φ hφ; exact (Finset.mem_filter.1 hφ).2)
    let _ : (constantsOn α).Structure M := constantsOn.structure x
    have : M ⊨ (T₀ : L[[α]].Theory) := by
      refine (Theory.model_iff _).2 fun ψ hψ => ?_
      rcases hT₀ hψ with h1 | ⟨φ, hφ, rfl⟩
      · exact ((LHom.onTheory_model _ T).2 inferInstance).realize_of_mem ψ h1
      · refine (Formula.realize_equivSentence M φ).2 ?_
        exact hx φ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, hψ, by simp⟩, hφ⟩)
    exact Theory.Model.isSatisfiable M
  obtain ⟨M⟩ := hT'
  let N : ModelType.{max u w', v, max u v w' w''} T' := ModelType.ulift.{_, _, _, w''} M
  have hN := Theory.model_union_iff.1 N.is_model
  let _ : L.Structure N := (L.lhomWithConstants α).reduct N
  have : (L.lhomWithConstants α).IsExpansionOn N := LHom.isExpansionOn_reduct _ _
  have : N ⊨ T := (LHom.onTheory_model _ T).1 hN.1
  refine ⟨.of T N, fun a => (L.con a : N), fun φ hφ => ?_⟩
  exact (Formula.realize_equivSentence N φ).1 (hN.2.realize_of_mem _ ⟨φ, hφ, rfl⟩)

/-! ### Elementary classes -/

/-- The class `K` of structures is elementary: it consists of the models of a theory. The structures
are nonempty and belong to the fixed universe `Type w`. -/
def IsElementary (K : (M : Type w) → [L.Structure M] → Prop) : Prop :=
  ∃ T : L.Theory, ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ T ↔ K M

/-- The class `K` of structures is basic elementary: it consists of the models of a sentence. The
structures are nonempty and belong to the fixed universe `Type w`. -/
def IsBasicElementary (K : (M : Type w) → [L.Structure M] → Prop) : Prop :=
  ∃ φ : L.Sentence, ∀ (M : Type w) [L.Structure M] [Nonempty M], M ⊨ φ ↔ K M

/-- The models of a sentence form an elementary class. -/
theorem IsBasicElementary.isElementary {K : (M : Type w) → [L.Structure M] → Prop}
    (h : IsBasicElementary K) : IsElementary K :=
  let ⟨φ, h⟩ := h
  ⟨{φ}, fun M _ _ => by rw [Theory.model_singleton_iff, h]⟩

/-- An elementary class is closed under elementary equivalence. -/
theorem IsElementary.iff_of_elementarilyEquivalent {K : (M : Type w) → [L.Structure M] → Prop}
    (h : IsElementary K) {M N : Type w} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (hMN : M ≅[L] N) : K M ↔ K N := by
  obtain ⟨T, hT⟩ := h
  rw [← hT, ← hT]
  exact hMN.theory_model_iff

/-- The models of a theory form a basic elementary class if and only if the theory is finitely
axiomatisable. -/
theorem isBasicElementary_models_iff :
    IsBasicElementary (fun (M : Type max u v w) [L.Structure M] => M ⊨ T) ↔
      FinitelyAxiomatizable T := by
  rw [finitelyAxiomatizable_iff_exists_sentence]
  refine exists_congr fun φ => ⟨fun h => ⟨?_, ?_⟩, fun h M _ _ => ?_⟩
  · exact entails_of_forall_model.{u, v, w} fun M =>
      Theory.model_singleton_iff.2 ((h M).2 inferInstance)
  · exact entails_of_forall_model.{u, v, w} fun M =>
      (h M).1 (Theory.model_singleton_iff.1 inferInstance)
  · exact ((h.model_iff M).trans Theory.model_singleton_iff).symm

/-- A class is basic elementary if and only if the class and its complement are elementary. -/
theorem isBasicElementary_iff {K : (M : Type max u v w) → [L.Structure M] → Prop} :
    IsBasicElementary K ↔
      IsElementary K ∧ IsElementary fun (M : Type max u v w) [L.Structure M] => ¬ K M := by
  constructor
  · intro h
    refine ⟨h.isElementary, ?_⟩
    obtain ⟨φ, h⟩ := h
    exact ⟨{φ.not}, fun M _ _ => by rw [Theory.model_singleton_iff, Sentence.realize_not, h]⟩
  · rintro ⟨⟨T, hT⟩, T', hT'⟩
    -- The two theories contradict each other, so finitely many of their members do.
    have hun : ¬ (T ∪ T').IsSatisfiable := fun h => by
      obtain ⟨M⟩ := exists_modelType.{u, v, w} h
      have hM := Theory.model_union_iff.1 M.is_model
      exact (hT' M).1 hM.2 ((hT M).1 hM.1)
    rw [isSatisfiable_iff_isFinitelySatisfiable, IsFinitelySatisfiable] at hun
    push Not at hun
    obtain ⟨s, hs, hun⟩ := hun
    have hfin : ((s : Set L.Sentence) ∩ T).Finite := s.finite_toSet.inter_of_left T
    obtain ⟨φ, hφ⟩ := exists_sentence_of_finite (T := (s : Set L.Sentence) ∩ T) hfin
    refine ⟨φ, fun M _ _ => ?_⟩
    rw [← Theory.model_singleton_iff, ← hφ.model_iff M]
    constructor
    · intro hM
      by_contra hK
      have hM' := (hT' M).2 hK
      refine hun ?_
      have : M ⊨ (s : L.Theory) := (Theory.model_iff _).2 fun ψ hψ =>
        (hs hψ).elim (fun h => hM.realize_of_mem ψ ⟨hψ, h⟩) (hM'.realize_of_mem ψ)
      exact Theory.Model.isSatisfiable M
    · exact fun hK => ((hT M).2 hK).mono inter_subset_right

end FiniteAxiomatizability
