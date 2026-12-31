/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FiniteAxiomatizability.Axiomatizable
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.ModelTheory.Order
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Orders and chains

Let `φ` be a formula with two free variables, read as a relation. If a theory has models with finite
chains for `φ` of any length, then it has a model with an infinite chain, and also one with an
infinite descending chain. So no theory can say that a relation is well-founded, unless it bounds
the length of the chains.

Completeness of an order cannot be expressed either, for a different reason: the orders of the
rational and of the real numbers satisfy the same sentences. This follows from the completeness of
the theory of dense linear orders without end points, which is in Mathlib.

The last two theorems say that no first-order theory in the language of orders has the wanted models
among the linear orders in `Type`. So there is none for the linear orders of all universes either.
They do not exclude an axiom of second order, or a theory with further symbols.

## Main results

* `exists_infinite_chain`, `exists_infinite_descending_chain`
* `exists_not_wellFounded_model`: well-foundedness is not preserved.
* `not_exists_theory_wellOrder`: no theory has exactly the well-orders as its models among the
  linear orders.
* `not_exists_theory_complete`: no theory has exactly the linear orders in which every bounded
  nonempty set has a supremum as its models.

## References

* H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd edition, Springer, 1994
* W. Hodges, *Model Theory*, Cambridge University Press, 1993
-/

@[expose] public section

universe u v w w'

namespace FiniteAxiomatizability

open FirstOrder Language Theory Set

variable {L : Language.{u, v}} {T : L.Theory} {φ : L.Formula (Fin 2)}

/-- The relation that a formula with two free variables defines in a structure. -/
def relOf (φ : L.Formula (Fin 2)) (M : Type*) [L.Structure M] (x y : M) : Prop := φ.Realize ![x, y]

/-- If there are models with chains `a 0, …, a (n - 1)` for `φ` of any finite length `n`, then there
is a model with an infinite chain. -/
theorem exists_infinite_chain
    (h : ∀ n : ℕ, ∃ (M : ModelType.{u, v, w} T) (a : ℕ → M),
      ∀ i j, i < j → j < n → relOf φ M (a i) (a j)) :
    ∃ (M : ModelType.{u, v, max u v w'} T) (a : ℕ → M), ∀ i j, i < j → relOf φ M (a i) (a j) := by
  classical
  let p : Set (L.Formula ℕ) := {ψ | ∃ i j, i < j ∧ ψ = φ.relabel ![i, j]}
  have hreal : ∀ {M : Type _} [L.Structure M] (a : ℕ → M) (i j : ℕ),
      (φ.relabel ![i, j]).Realize a ↔ relOf φ M (a i) (a j) := fun a i j => by
    rw [Formula.realize_relabel, relOf]
    refine iff_of_eq (congrArg _ (funext fun k => ?_))
    fin_cases k <;> rfl
  have hreal' : ∀ {M : Type _} [L.Structure M] (a : ℕ → M) (i j : ℕ),
      (φ.relabel ![i, j]).Realize a ↔ relOf φ M (a i) (a j) := fun a i j => by
    rw [Formula.realize_relabel, relOf]
    refine iff_of_eq (congrArg _ (funext fun k => ?_))
    fin_cases k <;> rfl
  obtain ⟨M, a, ha⟩ := exists_model.{u, v, w, 0, w'} (T := T) (p := p) fun s hs => by
    have hex : ∀ ψ ∈ s, ∃ i j, i < j ∧ ψ = φ.relabel ![i, j] := fun ψ hψ => hs hψ
    choose! g g' hg using hex
    obtain ⟨n, hn⟩ := (s.finite_toSet.image g').bddAbove
    obtain ⟨M, a, ha⟩ := h (n + 1)
    refine ⟨M, a, fun ψ hψ => ?_⟩
    rw [(hg ψ hψ).2, hreal]
    exact ha _ _ (hg ψ hψ).1 (Nat.lt_succ_iff.2 (hn ⟨ψ, hψ, rfl⟩))
  exact ⟨M, a, fun i j hij => (hreal' a i j).1 (ha _ ⟨i, j, hij, rfl⟩)⟩

/-- Under the same condition there is a model with an infinite descending chain. -/
theorem exists_infinite_descending_chain
    (h : ∀ n : ℕ, ∃ (M : ModelType.{u, v, w} T) (a : ℕ → M),
      ∀ i j, i < j → j < n → relOf φ M (a i) (a j)) :
    ∃ (M : ModelType.{u, v, max u v w'} T) (a : ℕ → M), ∀ i j, i < j → relOf φ M (a j) (a i) := by
  have hswap : ∀ {M : Type _} [L.Structure M] (x y : M),
      relOf (φ.relabel ![1, 0]) M x y ↔ relOf φ M y x := fun x y => by
    rw [relOf, Formula.realize_relabel, relOf]
    refine iff_of_eq (congrArg _ (funext fun k => ?_))
    fin_cases k <;> rfl
  have hswap' : ∀ {M : Type _} [L.Structure M] (x y : M),
      relOf (φ.relabel ![1, 0]) M x y ↔ relOf φ M y x := fun x y => by
    rw [relOf, Formula.realize_relabel, relOf]
    refine iff_of_eq (congrArg _ (funext fun k => ?_))
    fin_cases k <;> rfl
  obtain ⟨M, a, ha⟩ := exists_infinite_chain.{u, v, w, w'} (T := T) (φ := φ.relabel ![1, 0])
    fun n => by
      obtain ⟨M, a, ha⟩ := h n
      -- Read the finite chain backwards.
      exact ⟨M, fun i => a (n - 1 - i), fun i j hij hj => (hswap _ _).2
        (ha _ _ (by lia) (by lia))⟩
  exact ⟨M, a, fun i j hij => (hswap' _ _).1 (ha i j hij)⟩

/-- A theory with models that have arbitrarily long finite chains for `φ` has a model in which `φ`
is not well-founded. -/
theorem exists_not_wellFounded_model
    (h : ∀ n : ℕ, ∃ (M : ModelType.{u, v, w} T) (a : ℕ → M),
      ∀ i j, i < j → j < n → relOf φ M (a i) (a j)) :
    ∃ M : ModelType.{u, v, max u v w'} T, ¬ WellFounded (relOf φ M) := by
  obtain ⟨M, a, ha⟩ := exists_infinite_descending_chain.{u, v, w, w'} h
  refine ⟨M, fun hwf => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (range a) (range_nonempty a)
  exact hmin _ ⟨n + 1, rfl⟩ (ha n (n + 1) n.lt_succ_self)

/-! ### Linear orders -/

/-- The formula `x < y` in the language of orders. -/
def ltFormula : Language.order.Formula (Fin 2) :=
  Term.lt (Term.var (.inl 0)) (Term.var (.inl 1))

/-- In a preorder the formula `ltFormula` defines the strict order. -/
theorem relOf_ltFormula {M : Type*} [Preorder M] [Language.order.Structure M]
    [Language.order.OrderedStructure M] {x y : M} : relOf ltFormula M x y ↔ x < y := by
  simp [relOf, ltFormula, Formula.Realize, Term.realize_lt]

/-- A structure for the language of orders is determined by its relation. -/
theorem orderStructure_eq {M : Type*} [LE M] (S : Language.order.Structure M)
    [h : Language.order.OrderedStructure M] : orderStructure M = S := by
  ext
  case funMap n f xs => exact isEmptyElim f
  case RelMap n r xs =>
    match n, r with
    | 2, .le => exact (h.relMap_leSymb xs).symm

theorem orderedStructure_orderStructure (M : Type*) [LE M] :
    @Language.OrderedStructure Language.order M _ _ (orderStructure M) :=
  let _ := orderStructure M
  ⟨fun _ => Iff.rfl⟩

/-- Among the linear orders, the well-orders cannot be described by a first-order theory in the
language of orders. -/
theorem not_exists_theory_wellOrder : ¬ ∃ T : Language.order.Theory,
    ∀ (M : Type) [LinearOrder M] [Nonempty M],
      (letI := orderStructure M; M ⊨ T) ↔ WellFoundedLT M := by
  classical
  rintro ⟨T, hT⟩
  -- The natural numbers have finite chains of any length.
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  have := orderedStructure_orderStructure ℕ
  have : ℕ ⊨ T := (hT ℕ).2 inferInstance
  have h1 : ℕ ⊨ T ∪ Language.order.linearOrderTheory :=
    Theory.model_union_iff.2 ⟨this, inferInstance⟩
  obtain ⟨M, hM⟩ := exists_not_wellFounded_model.{0, 0, 0, 0}
    (T := T ∪ Language.order.linearOrderTheory) (φ := ltFormula) fun _ =>
    ⟨.of _ ℕ, fun i => i, fun i j hij _ => (relOf_ltFormula (M := ℕ)).2 hij⟩
  have h2 := Theory.model_union_iff.1 M.is_model
  have := h2.2
  let _ : LinearOrder M := Language.order.linearOrderOfModels M
  have : Language.order.OrderedStructure M := inferInstance
  have h3 : WellFoundedLT M := (hT M).1 (by rw [orderStructure_eq M.struc]; exact h2.1)
  have h4 : relOf ltFormula M = (· < ·) := funext₂ fun _ _ => propext relOf_ltFormula
  exact hM (h4 ▸ h3)

/-- The rational and the real numbers satisfy the same sentences of the language of orders. -/
theorem rat_elementarilyEquivalent_real :
    @ElementarilyEquivalent Language.order ℚ ℝ (orderStructure ℚ) (orderStructure ℝ) := by
  let _ := orderStructure ℚ
  let _ := orderStructure ℝ
  have := orderedStructure_orderStructure ℚ
  have := orderedStructure_orderStructure ℝ
  exact dlo_isComplete.models_elementarily_equivalent ℚ ℝ

/-- Among the linear orders, those in which every nonempty set with an upper bound has a supremum
cannot be described by a first-order theory in the language of orders. -/
theorem not_exists_theory_complete : ¬ ∃ T : Language.order.Theory,
    ∀ (M : Type) [LinearOrder M] [Nonempty M],
      (letI := orderStructure M; M ⊨ T) ↔
        ∀ S : Set M, S.Nonempty → BddAbove S → ∃ x, IsLUB S x := by
  rintro ⟨T, hT⟩
  have h1 := (hT ℝ).2 fun S h h' => Real.exists_isLUB h h'
  have h2 := (hT ℚ).1 <| by
    let _ := orderStructure ℚ
    let _ := orderStructure ℝ
    exact (rat_elementarilyEquivalent_real.theory_model_iff (T := T)).2 h1
  -- The rational numbers below the square root of two have no rational supremum.
  obtain ⟨x, hx⟩ := h2 {q : ℚ | (q : ℝ) < √2} ⟨0, by simp⟩ ⟨2, fun q hq => by
    have h3 : (q : ℝ) < √2 := hq
    have h4 : √2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
    exact_mod_cast (h3.trans h4).le⟩
  rcases lt_trichotomy (x : ℝ) √2 with h | h | h
  · obtain ⟨q, h3, h4⟩ := exists_rat_btwn h
    exact (hx.1 h4).not_gt (by exact_mod_cast h3)
  · exact irrational_sqrt_two ⟨x, h⟩
  · obtain ⟨q, h3, h4⟩ := exists_rat_btwn h
    refine (hx.2 fun r hr => ?_).not_gt (show q < x by exact_mod_cast h4)
    have h5 : (r : ℝ) < √2 := hr
    exact_mod_cast (h5.trans h3).le

end FiniteAxiomatizability
