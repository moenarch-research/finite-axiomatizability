/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.ModelTheory.Satisfiability

/-!
# Independence

A sentence is *independent* of a theory if neither it nor its negation follows. Consequence is the
semantic relation of Mathlib, which quantifies over models. So independence is shown by two models:
one in which the sentence holds, and one in which it fails.

A theory is an *independent set of axioms* if no axiom follows from the others. Every finite theory
has an independent subset that is equivalent to it, and every countable theory is equivalent to an
independent one.

## Main results

* `independent_iff_exists_models`: the method of two models.
* `isComplete_iff_forall_not_independent`: complete theories.
* `exists_isIndependentSet_subset`: finite theories have independent axiomatisations.
* `exists_isIndependentSet_of_countable`: so do countable theories (Tarski).

## References

* W. Hodges, *Model Theory*, Cambridge University Press, 1993
* D. Marker, *Model Theory: An Introduction*, Springer, 2002
* I. Reznikoff, *Tout ensemble de formules de la logique classique est équivalent à un ensemble
  indépendant*, Comptes rendus de l'Académie des sciences 260 (1965), 2385–2388 (all theories; the
  countable case is attributed to Tarski there)
-/

@[expose] public section

universe u v w

namespace FiniteAxiomatizability

open FirstOrder Language Theory Set

variable {L : Language.{u, v}} {T T' T'' : L.Theory} {φ ψ : L.Sentence}

/-! ### Equivalent theories -/

/-- The theory `T` has all members of `T'` as consequences. -/
def Entails (T T' : L.Theory) : Prop := ∀ φ ∈ T', T ⊨ᵇ φ

/-- Two theories are equivalent if each one has the members of the other as consequences. -/
def Equivalent (T T' : L.Theory) : Prop := Entails T T' ∧ Entails T' T

/-- If `T` entails `T'`, every model of `T` is a model of `T'`. -/
theorem Entails.model (h : Entails T T') (M : Type*) [L.Structure M] [Nonempty M] (hM : M ⊨ T) :
    M ⊨ T' :=
  (model_iff T').2 fun φ hφ => (h φ hφ).realize_sentence M

/-- A theory entails another one iff all its models are models of the other. -/
theorem entails_iff : Entails T T' ↔ ∀ M : ModelType.{u, v, max u v} T, M ⊨ T' :=
  ⟨fun h M => h.model M inferInstance, fun h φ hφ =>
    models_sentence_iff.2 fun M => (h M).realize_of_mem φ hφ⟩

/-- A theory entails each of its parts. -/
theorem entails_of_subset (h : T' ⊆ T) : Entails T T' := fun _ hφ => models_sentence_of_mem (h hφ)

/-- Entailment of theories is transitive. -/
theorem Entails.trans (h : Entails T T') (h' : Entails T' T'') : Entails T T'' :=
  entails_iff.2 fun M => h'.model M (h.model M inferInstance)

theorem Entails.models (h : Entails T T') (hφ : T' ⊨ᵇ φ) : T ⊨ᵇ φ :=
  models_sentence_iff.2 fun M => by
    have := h.model M inferInstance
    exact hφ.realize_sentence M

namespace Equivalent

@[refl]
theorem refl (T : L.Theory) : Equivalent T T :=
  ⟨entails_of_subset Subset.rfl, entails_of_subset Subset.rfl⟩

@[symm]
theorem symm (h : Equivalent T T') : Equivalent T' T := ⟨h.2, h.1⟩

@[trans]
theorem trans (h : Equivalent T T') (h' : Equivalent T' T'') : Equivalent T T'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

/-- Equivalent theories have the same models. -/
theorem model_iff (h : Equivalent T T') (M : Type*) [L.Structure M] [Nonempty M] :
    M ⊨ T ↔ M ⊨ T' :=
  ⟨h.1.model M, h.2.model M⟩

/-- Equivalent theories have the same consequences. -/
theorem models_iff (h : Equivalent T T') : T ⊨ᵇ φ ↔ T' ⊨ᵇ φ := ⟨h.2.models, h.1.models⟩

end Equivalent

/-- Theories with the same models in the smallest universe are equivalent. -/
theorem equivalent_iff : Equivalent T T' ↔
    ∀ (M : Type max u v) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T' := by
  refine ⟨fun h M _ _ => h.model_iff M, fun h => ⟨?_, ?_⟩⟩
  · exact entails_iff.2 fun M => (h M).1 inferInstance
  · exact entails_iff.2 fun M => (h M).2 inferInstance

/-- A satisfiable theory has a model in each universe that is large enough for the language. -/
theorem exists_modelType (h : T.IsSatisfiable) : Nonempty (ModelType.{u, v, max u v w} T) :=
  h.map ModelType.ulift.{u, v, max u v, w}

/-- Consequence can be tested with the models in a larger universe. -/
theorem entails_of_forall_model (h : ∀ M : ModelType.{u, v, max u v w} T, M ⊨ T') :
    Entails T T' := fun φ hφ => by
  rw [models_iff_not_satisfiable]
  intro hs
  obtain ⟨M⟩ := exists_modelType.{u, v, w} hs
  have hM := Theory.model_union_iff.1 M.is_model
  have := hM.1
  exact (Sentence.realize_not M).1 (Theory.model_singleton_iff.1 hM.2)
    ((h (.of T M)).realize_of_mem φ hφ)

/-! ### Independent sentences -/

/-- The sentence `φ` is independent of `T`: neither `φ` nor its negation follows. -/
def Independent (T : L.Theory) (φ : L.Sentence) : Prop := ¬ T ⊨ᵇ φ ∧ ¬ T ⊨ᵇ φ.not

/-- A sentence does not follow if it fails in some model. -/
theorem not_models_of_model (M : Type*) [L.Structure M] [Nonempty M] (hM : M ⊨ T) (h : ¬ M ⊨ φ) :
    ¬ T ⊨ᵇ φ := fun h' => h (h'.realize_sentence M)

/-- If a sentence does not follow, then it fails in some model. -/
theorem exists_model_of_not_models (h : ¬ T ⊨ᵇ φ) :
    ∃ M : ModelType.{u, v, max u v} T, ¬ M ⊨ φ := by
  rw [models_sentence_iff] at h
  exact not_forall.1 h

/-- The method of two models: a sentence is independent if it holds in one model of the theory and
fails in another one. The models may live in different universes. -/
theorem independent_of_models (M N : Type*) [L.Structure M] [Nonempty M] [L.Structure N]
    [Nonempty N] (hM : M ⊨ T) (hN : N ⊨ T) (h : M ⊨ φ) (h' : ¬ N ⊨ φ) : Independent T φ :=
  ⟨not_models_of_model N hN h', not_models_of_model M hM fun h1 => (Sentence.realize_not M).1 h1 h⟩

/-- The method of two models is complete: every independent sentence has two such models. -/
theorem independent_iff_exists_models : Independent T φ ↔
    (∃ M : ModelType.{u, v, max u v} T, M ⊨ φ) ∧ ∃ N : ModelType.{u, v, max u v} T, ¬ N ⊨ φ := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨M, hM⟩ := exists_model_of_not_models h2
    exact ⟨⟨M, not_not.1 fun h => hM ((Sentence.realize_not M).2 h)⟩, exists_model_of_not_models h1⟩
  · rintro ⟨⟨M, hM⟩, N, hN⟩
    exact independent_of_models M N inferInstance inferInstance hM hN

/-- A sentence is independent if and only if it and its negation can both be added consistently. -/
theorem independent_iff_isSatisfiable :
    Independent T φ ↔ (T ∪ {φ}).IsSatisfiable ∧ (T ∪ {φ.not}).IsSatisfiable := by
  have h : ∀ ψ : L.Sentence, (T ∪ {ψ}).IsSatisfiable ↔
      ∃ M : ModelType.{u, v, max u v} T, M ⊨ ψ := by
    refine fun ψ => ⟨fun ⟨M⟩ => ?_, fun ⟨M, hM⟩ => ?_⟩
    · have hM := Theory.model_union_iff.1 M.is_model
      have := hM.1
      exact ⟨.of T M, Theory.model_singleton_iff.1 hM.2⟩
    · have : M ⊨ T ∪ {ψ} := Theory.model_union_iff.2 ⟨inferInstance, by simpa using hM⟩
      exact Theory.Model.isSatisfiable M
  rw [independent_iff_exists_models, h, h]
  simp only [Sentence.realize_not]

/-- If a sentence is independent of `T`, so is its negation. -/
theorem Independent.not (h : Independent T φ) : Independent T φ.not := by
  rw [independent_iff_exists_models] at h ⊢
  simpa only [Sentence.realize_not, not_not] using h.symm

/-- Independence is inherited by weaker theories. -/
theorem Independent.mono (h : Independent T φ) (h' : Entails T T') : Independent T' φ :=
  ⟨fun h1 => h.1 (h'.models h1), fun h1 => h.2 (h'.models h1)⟩

/-- A theory is complete if and only if it is satisfiable and no sentence is independent of it. -/
theorem isComplete_iff_forall_not_independent :
    T.IsComplete ↔ T.IsSatisfiable ∧ ∀ φ, ¬ Independent T φ := by
  simp only [IsComplete, Independent, not_and_or, not_not]

/-! ### Independent sets of axioms -/

/-- No member of the theory follows from the other ones. -/
def IsIndependentSet (T : L.Theory) : Prop := ∀ φ ∈ T, ¬ (T \ {φ}) ⊨ᵇ φ

/-- For each axiom of an independent set there is a model of all other axioms in which it fails. -/
theorem isIndependentSet_iff : IsIndependentSet T ↔
    ∀ φ ∈ T, ∃ M : ModelType.{u, v, max u v} (T \ {φ}), ¬ M ⊨ φ :=
  ⟨fun h φ hφ => exists_model_of_not_models (h φ hφ), fun h φ hφ h' =>
    let ⟨M, hM⟩ := h φ hφ
    hM (h'.realize_sentence M)⟩

/-- Every finite theory has an equivalent subset that is an independent set of axioms. -/
theorem exists_isIndependentSet_subset (hT : T.Finite) :
    ∃ T' ⊆ T, IsIndependentSet T' ∧ Equivalent T T' := by
  -- Take a smallest subset that entails everything.
  have hfin : {T' : L.Theory | T' ⊆ T ∧ Entails T' T}.Finite :=
    Set.Finite.subset (Set.Finite.finite_subsets hT) fun _ h => h.1
  obtain ⟨T', hT', hmin⟩ := hfin.exists_minimal ⟨T, Subset.rfl, entails_of_subset Subset.rfl⟩
  refine ⟨T', hT'.1, fun φ hφ h => ?_, entails_of_subset hT'.1, hT'.2⟩
  have h1 : Entails (T' \ {φ}) T' := fun ψ hψ => by
    by_cases he : ψ = φ
    · exact he ▸ h
    · exact models_sentence_of_mem ⟨hψ, he⟩
  exact (hmin ⟨sdiff_subset.trans hT'.1, h1.trans hT'.2⟩ sdiff_subset hφ).2 rfl

/-- The conjunction of the first members of a sequence of sentences. -/
def conj (s : ℕ → L.Sentence) : ℕ → L.Sentence
  | 0 => s 0
  | n + 1 => conj s n ⊓ s (n + 1)

theorem realize_conj {s : ℕ → L.Sentence} {n : ℕ} {M : Type*} [L.Structure M] :
    M ⊨ conj s n ↔ ∀ k ≤ n, M ⊨ s k := by
  induction n with
  | zero => simp [conj]
  | succ n ih =>
    rw [conj, Sentence.realize_inf, ih]
    exact ⟨fun h k hk => (Nat.le_succ_iff.1 hk).elim (h.1 k) fun h' => h' ▸ h.2,
      fun h => ⟨fun k hk => h k (hk.trans n.le_succ), h _ le_rfl⟩⟩

/-- The implications from which the independent axioms are taken. -/
def step (s : ℕ → L.Sentence) : ℕ → L.Sentence
  | 0 => s 0
  | n + 1 => (conj s n).imp (s (n + 1))

theorem realize_step {s : ℕ → L.Sentence} {n : ℕ} {M : Type*} [L.Structure M] :
    M ⊨ step s n ↔ ((∀ k < n, M ⊨ s k) → M ⊨ s n) := by
  cases n with
  | zero => simp [step]
  | succ n => simp only [step, Sentence.realize_imp, realize_conj, Nat.lt_succ_iff]

/-- Every countable theory is equivalent to an independent set of axioms (Tarski). -/
theorem exists_isIndependentSet_of_countable (hT : T.Countable) :
    ∃ T' : L.Theory, IsIndependentSet T' ∧ Equivalent T T' := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, fun _ h => h.elim, .refl _⟩
  obtain ⟨s, rfl⟩ := hT.exists_eq_range hne
  -- Take the implications that are not true in all structures.
  let T' : L.Theory := {φ | ∃ n, φ = step s n ∧ ¬ (∅ : L.Theory) ⊨ᵇ step s n}
  refine ⟨T', ?_, ?_⟩
  · rintro _ ⟨n, rfl, hn⟩ h
    -- In a model where the implication with number `n` fails, all others hold.
    obtain ⟨M, hM⟩ := exists_model_of_not_models hn
    have hM' := hM
    rw [realize_step, not_imp] at hM'
    refine hM (@ModelsBoundedFormula.realize_sentence _ _ _ h M _ ?_ _)
    refine (Theory.model_iff _).2 ?_
    rintro _ ⟨⟨m, rfl, -⟩, hne⟩
    refine realize_step.2 fun hm => ?_
    rcases lt_trichotomy m n with h1 | rfl | h1
    · exact hM'.1 m h1
    · exact absurd rfl hne
    · exact absurd (hm n h1) hM'.2
  · refine equivalent_iff.2 fun M _ _ => ?_
    simp only [Theory.model_iff, forall_mem_range]
    constructor
    · rintro h _ ⟨n, rfl, -⟩
      exact realize_step.2 fun _ => h n
    · intro h n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : (∅ : L.Theory) ⊨ᵇ step s n
        · exact realize_step.1 (hn.realize_sentence M) ih
        · exact realize_step.1 (h _ ⟨n, rfl, hn⟩) ih

end FiniteAxiomatizability
