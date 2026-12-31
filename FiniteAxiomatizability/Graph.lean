/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FiniteAxiomatizability.Axiomatizable
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.ModelTheory.Graph
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Graphs

In the language of graphs a formula can say that two vertices are joined by a walk of a given
length. It cannot say that they are joined by a walk of some length. So no theory has exactly the
connected graphs as its models, if all graphs are considered, finite and infinite ones. The
witnesses are the paths, in which the two ends are far apart.

A graph has a colouring with two colours if and only if it has no closed walk of odd length. This
gives infinitely many axioms, and by the cycles of odd length finitely many are not enough.

The statements are about all graphs. For classes of finite graphs compactness is of no use, and they
are not treated here.

## Main results

* `realize_walkFormula`: walks of length `n` are definable.
* `not_exists_theory_connected`: connectedness, for graphs of all cardinalities.
* `model_bipartite_iff`, `not_finitelyAxiomatizable_bipartite`: colourings with two colours.

## References

* R. Diestel, *Graph Theory*, 5th edition, Springer, 2017
* H.-D. Ebbinghaus and J. Flum, *Finite Model Theory*, Springer, 1995
-/

@[expose] public section

namespace FiniteAxiomatizability

open FirstOrder Language Theory Set

namespace Graph

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-! ### Walks of a given length -/

/-- A sequence of `n` steps along edges is a walk of length `n`. -/
theorem exists_walk_of_forall_adj {w : ℕ → V} (h : ∀ i < n, G.Adj (w i) (w (i + 1))) :
    ∃ p : G.Walk (w 0) (w n), p.length = n := by
  induction n with
  | zero => exact ⟨.nil, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih fun i hi => h i (hi.trans n.lt_succ_self)
    exact ⟨p.concat (h n n.lt_succ_self), by rw [SimpleGraph.Walk.length_concat, hp]⟩

/-- There is a walk of length `n` from `x` to `y` if and only if there are `n + 1` vertices with
edges between neighbours, from `x` to `y`. -/
theorem exists_walk_iff {x y : V} : (∃ p : G.Walk x y, p.length = n) ↔
    ∃ w : Fin (n + 1) → V, x = w 0 ∧ y = w (Fin.last n) ∧
      ∀ i : Fin n, G.Adj (w i.castSucc) (w i.succ) := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨fun i => p.getVert i, by simp, by simp, fun i => ?_⟩
    simpa using p.adj_getVert_succ i.2
  · rintro ⟨w, rfl, rfl, h⟩
    let w' : ℕ → V := fun i => if hi : i < n + 1 then w ⟨i, hi⟩ else w 0
    obtain ⟨p, hp⟩ := exists_walk_of_forall_adj (G := G) (w := w') (n := n) fun i hi => by
      have h1 : i < n + 1 := hi.trans n.lt_succ_self
      have h2 : i + 1 < n + 1 := Nat.succ_lt_succ hi
      simp only [w', h1, h2, dite_true]
      exact h ⟨i, hi⟩
    have h0 : w' 0 = w 0 := by simp [w']
    have h1 : w' n = w (Fin.last n) := by simp [w', Fin.last]
    exact ⟨p.copy h0 h1, by rw [SimpleGraph.Walk.length_copy, hp]⟩

/-- The formula that says that there is a walk of length `n` from the first to the second variable.
-/
noncomputable def walkFormula (n : ℕ) : Language.graph.Formula (Fin 2) :=
  Formula.iExs (Fin (n + 1)) <|
    (Term.var (.inl 0)).equal (Term.var (.inr 0)) ⊓
      ((Term.var (.inl 1)).equal (Term.var (.inr (Fin.last n))) ⊓
        Formula.iInf fun i : Fin n =>
          adj.formula₂ (Term.var (.inr i.castSucc)) (Term.var (.inr i.succ)))

/-- `walkFormula n` is true of two vertices iff a walk of length `n` leads from the first to the
second. -/
theorem realize_walkFormula {x : Fin 2 → V} :
    (letI := G.structure; (walkFormula n).Realize x) ↔ ∃ p : G.Walk (x 0) (x 1), p.length = n := by
  let _ := G.structure
  rw [exists_walk_iff, walkFormula, Formula.realize_iExs]
  refine exists_congr fun w => ?_
  rw [Formula.realize_inf, Formula.realize_inf, Formula.realize_iInf, Formula.realize_equal,
    Formula.realize_equal]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i => ?_))
  rw [Formula.realize_rel₂]
  exact Iff.rfl

/-! ### Connectedness -/

/-- In a path every step changes the number of the vertex by one, so a walk to the vertex with
number `k` from the first one has at least `k` steps. -/
theorem val_le_length_pathGraph {x y : Fin n} (p : (SimpleGraph.pathGraph n).Walk x y) :
    (y : ℕ) ≤ x + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.pathGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    lia

/-- No first-order theory in the language of graphs has exactly the connected graphs as its models.
This is about graphs of all cardinalities. It does not say that connectedness is not definable among
the finite graphs. -/
theorem not_exists_theory_connected : ¬ ∃ T : Language.graph.Theory,
    ∀ (V : Type) [Nonempty V] (G : SimpleGraph V),
      (letI := G.structure; V ⊨ T) ↔ G.Connected := by
  classical
  rintro ⟨T, hT⟩
  -- By compactness there are two vertices without a walk of any length between them.
  obtain ⟨⟨M⟩, x, hx⟩ := exists_model.{0, 0, 0, 0, 0} (T := T ∪ Theory.simpleGraph)
    (p := range fun n => (walkFormula n).not) fun s hs => by
      have hex : ∀ φ ∈ s, ∃ n, (walkFormula n).not = φ := fun φ hφ => hs hφ
      choose! g hg using hex
      obtain ⟨n, hn⟩ := (s.finite_toSet.image g).bddAbove
      let _ := (SimpleGraph.pathGraph (n + 2)).structure
      have : Fin (n + 2) ⊨ T ∪ Theory.simpleGraph := Theory.model_union_iff.2
        ⟨(hT _ _).2 (SimpleGraph.connected_pathGraph_add_one _), inferInstance⟩
      refine ⟨.of _ (Fin (n + 2)), ![(0 : Fin (n + 2)), Fin.last (n + 1)], fun φ hφ => ?_⟩
      rw [← hg φ hφ, Formula.realize_not]
      refine mt (realize_walkFormula (G := SimpleGraph.pathGraph (n + 2))).1 ?_
      rintro ⟨p, hp⟩
      have h1 : g φ ≤ n := hn ⟨φ, hφ, rfl⟩
      have h2 : n + 1 ≤ 0 + p.length := val_le_length_pathGraph p
      lia
  rename_i S hM _
  have hM' := Theory.model_union_iff.1 hM
  have := hM'.2
  have hS : (simpleGraphOfStructure M).structure = S := structure_simpleGraphOfStructure
  generalize simpleGraphOfStructure M = G at hS
  subst hS
  obtain ⟨p⟩ := ((hT M G).1 hM'.1).preconnected (x 0) (x 1)
  exact hx _ ⟨p.length, rfl⟩ (realize_walkFormula.2 ⟨p, rfl⟩)

/-! ### Bipartite graphs -/

/-- There is no closed walk of length `2 n + 1`. -/
noncomputable def noOddWalk (n : ℕ) : Language.graph.Sentence :=
  Formula.iAlls (Fin 1) ((walkFormula (2 * n + 1)).relabel fun _ => Sum.inr 0).not

/-- `noOddWalk n` is true in a graph iff no closed walk has the length `2 n + 1`. -/
theorem realize_noOddWalk : (letI := G.structure; V ⊨ noOddWalk n) ↔
    ∀ (x : V) (p : G.Walk x x), p.length ≠ 2 * n + 1 := by
  let _ := G.structure
  rw [Sentence.Realize, noOddWalk, Formula.realize_iAlls]
  simp only [Formula.realize_not, Formula.realize_relabel, realize_walkFormula, not_exists]
  exact ⟨fun h x => h fun _ => x, fun h x => h (x 0)⟩

/-- The theory of the bipartite graphs. -/
noncomputable def bipartite : Language.graph.Theory := Theory.simpleGraph ∪ range noOddWalk

/-- The models are the graphs that can be coloured with two colours. -/
theorem model_bipartite_iff : (letI := G.structure; V ⊨ bipartite) ↔ G.Colorable 2 := by
  let _ := G.structure
  rw [bipartite, Theory.model_union_iff, and_iff_right (inferInstance : V ⊨ Theory.simpleGraph),
    Theory.model_iff, forall_mem_range]
  rw [show G.Colorable 2 ↔ _ from SimpleGraph.isBipartite_iff_forall_walk_even_length]
  simp only [realize_noOddWalk]
  constructor
  · intro h x p
    by_contra hp
    obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.1 hp
    exact h n x p hn
  · intro h n x p hp
    exact Nat.not_even_iff_odd.2 ⟨n, hp⟩ (h x p)

/-- Along a walk in a cycle one can count the steps in one direction minus those in the other one.
This number has the parity of the length, is not larger, and determines the end modulo the length of
the cycle. -/
theorem exists_winding {x y : Fin (n + 2)} (p : (SimpleGraph.cycleGraph (n + 2)).Walk x y) :
    ∃ z : ℤ, |z| ≤ p.length ∧ (2 : ℤ) ∣ z - p.length ∧ ((n : ℤ) + 2) ∣ (y : ℤ) - x - z := by
  induction p with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | @cons x u y h p ih =>
    obtain ⟨z, h1, h2, h3⟩ := ih
    have hstep : ∀ a b : Fin (n + 2), a - b = 1 → ((n : ℤ) + 2) ∣ (a : ℤ) - b - 1 := by
      intro a b hab
      have h4 : a = b + 1 := sub_eq_iff_eq_add'.1 hab
      rw [h4, Fin.val_add]
      have h5 := Int.emod_add_mul_ediv ((b : ℤ) + 1) ((n : ℤ) + 2)
      refine ⟨-(((b : ℤ) + 1) / ((n : ℤ) + 2)), ?_⟩
      push_cast [Fin.val_one]
      linarith
    rw [SimpleGraph.cycleGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    rcases h with h | h
    · refine ⟨z - 1, ?_, ?_, ?_⟩
      · rw [abs_le] at h1 ⊢; constructor <;> linarith
      · have : z - 1 - ((p.length : ℤ) + 1) = z - p.length - 2 := by ring
        rw [this]; exact h2.sub (dvd_refl 2)
      · have := h3.sub (hstep _ _ h)
        convert this using 1; ring
    · refine ⟨z + 1, ?_, ?_, ?_⟩
      · rw [abs_le] at h1 ⊢; constructor <;> linarith
      · have : z + 1 - ((p.length : ℤ) + 1) = z - p.length := by ring
        rw [this]; exact h2
      · have := h3.add (hstep _ _ h)
        convert this using 1; ring

/-- A closed walk of odd length in a cycle is at least as long as the cycle. -/
theorem le_length_of_odd {x : Fin (n + 2)} (p : (SimpleGraph.cycleGraph (n + 2)).Walk x x)
    (hp : Odd p.length) : n + 2 ≤ p.length := by
  obtain ⟨z, h1, h2, h3⟩ := exists_winding p
  by_contra! hlt
  have hz : z = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := (n : ℤ) + 2) ?_ (h1.trans_lt (by exact_mod_cast hlt))
    simpa using h3
  obtain ⟨k, hk⟩ := hp
  subst hz
  lia

/-- The bipartite graphs are not finitely axiomatisable. -/
theorem not_finitelyAxiomatizable_bipartite : ¬ FinitelyAxiomatizable bipartite := by
  refine not_finitelyAxiomatizable_union_range.{0, 0, 0} fun n => ?_
  -- Take the cycle of length `2 n + 3`.
  let C := SimpleGraph.cycleGraph (2 * n + 1 + 2)
  let _ := C.structure
  refine ⟨.of _ (Fin (2 * n + 1 + 2)), fun k hk => ?_, ?_⟩
  · refine (realize_noOddWalk (G := C)).2 fun x p hp => ?_
    have := le_length_of_odd p ⟨k, hp⟩
    lia
  · by_contra! h
    have h1 : Fin (2 * n + 1 + 2) ⊨ bipartite := Theory.model_union_iff.2
      ⟨inferInstance, (Theory.model_iff _).2 (forall_mem_range.2 h)⟩
    have h2 : C.Colorable 2 := model_bipartite_iff.1 h1
    have h3 := SimpleGraph.chromaticNumber_cycleGraph_of_odd (2 * n + 1 + 2) (by lia)
      ⟨n + 1, by lia⟩
    have h4 : (3 : ℕ∞) ≤ 2 := h3 ▸ h2.chromaticNumber_le
    exact absurd h4 (by decide)

end Graph

end FiniteAxiomatizability
