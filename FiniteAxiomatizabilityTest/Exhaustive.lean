/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FiniteAxiomatizability
import Mathlib.Data.Fintype.Pi

/-! Exhaustive checks: the axioms of groups in all structures on two and three elements, and the
formulas for walks in all graphs with four vertices. -/

namespace FiniteAxiomatizabilityTest.Exhaustive

open FirstOrder Language Theory Set FiniteAxiomatizability
open FiniteAxiomatizability.Group

/-! ### The axioms of groups -/

section Groups

variable {n : ℕ}

/-- A structure for the language of groups: any element, any function and any operation. -/
@[implicit_reducible]
def struct (e : Fin n) (i : Fin n → Fin n) (m : Fin n → Fin n → Fin n) :
    groupLanguage.Structure (Fin n) where
  funMap
    | .one, _ => e
    | .inv, x => i (x 0)
    | .mul, x => m (x 0) (x 1)
  RelMap r := nomatch r

/-- The structure satisfies the sentence. -/
abbrev Sat (e : Fin n) (i : Fin n → Fin n) (m : Fin n → Fin n → Fin n)
    (φ : groupLanguage.Sentence) : Prop := letI := struct e i m; Fin n ⊨ φ

variable (e : Fin n) (i : Fin n → Fin n) (m : Fin n → Fin n → Fin n)

instance : Decidable (Sat e i m assocSentence) :=
  inferInstanceAs (Decidable (∀ x y z, m (m x y) z = m x (m y z)))

instance : Decidable (Sat e i m oneMulSentence) :=
  inferInstanceAs (Decidable (∀ x, m e x = x))

instance : Decidable (Sat e i m invMulSentence) :=
  inferInstanceAs (Decidable (∀ x, m (i x) x = e))

instance : Decidable (Sat e i m commSentence) :=
  inferInstanceAs (Decidable (∀ x y, m x y = m y x))

theorem model_groupTheory_iff : (letI := struct e i m; Fin n ⊨ groupTheory) ↔
    Sat e i m assocSentence ∧ Sat e i m oneMulSentence ∧ Sat e i m invMulSentence := by
  simp only [groupTheory, Theory.model_insert_iff, Theory.model_singleton_iff]

instance : Decidable (letI := struct e i m; Fin n ⊨ groupTheory) :=
  decidable_of_iff' _ (model_groupTheory_iff e i m)

/-- The axioms of the textbook, with the laws for the unit and the inverse on both sides. -/
def IsGroup : Prop :=
  (∀ x y z, m (m x y) z = m x (m y z)) ∧ (∀ x, m e x = x ∧ m x e = x) ∧
    ∀ x, m (i x) x = e ∧ m x (i x) = e

instance : Decidable (IsGroup e i m) := by unfold IsGroup; infer_instance

/-- The three axioms on one side are enough, in all 128 structures on two elements. -/
example : ∀ e i, ∀ m : Fin 2 → Fin 2 → Fin 2,
    (letI := struct e i m; Fin 2 ⊨ groupTheory) ↔ IsGroup e i m := by decide +kernel

-- Two of the structures on two elements are groups, one for each choice of the unit, and both
-- satisfy the commutative law.
#guard (Finset.univ.filter fun s : Fin 2 × (Fin 2 → Fin 2) × (Fin 2 → Fin 2 → Fin 2) =>
  letI := struct s.1 s.2.1 s.2.2; Fin 2 ⊨ groupTheory).card = 2
example : ∀ e i, ∀ m : Fin 2 → Fin 2 → Fin 2, (letI := struct e i m; Fin 2 ⊨ groupTheory) →
    Sat e i m commSentence := by decide +kernel

/-- The operation on three elements whose table is `t`, in base three. -/
def op (t : ℕ) (x y : Fin 3) : Fin 3 := Fin.ofNat 3 (t / 3 ^ (3 * x.val + y.val))

/-- The function on three elements whose table is `t`. -/
def fn (t : ℕ) (x : Fin 3) : Fin 3 := Fin.ofNat 3 (t / 3 ^ x.val)

/-- The group structures on three elements with the unit `e`, found with the sentences. The
operations are first tested for the law of the unit. The result gives the tables of the inverse and
of the product. -/
def groups (e : Fin 3) : List (ℕ × ℕ) :=
  ((List.range 19683).filter fun t => decide (Sat e id (op t) oneMulSentence)).flatMap fun t =>
    ((List.range 27).filter fun f =>
      decide (letI := struct e (fn f) (op t); Fin 3 ⊨ groupTheory)).map (·, t)

-- For each unit there is one, the cyclic group.
#guard (List.finRange 3).all fun e => (groups e).length = 1 && (groups e).all fun p =>
  decide (IsGroup e (fn p.1) (op p.2) ∧ Sat e (fn p.1) (op p.2) commSentence)

/-- None of the three axioms follows from the other two: in structures on two elements each of them
fails alone. -/
theorem isIndependentSet_groupTheory : IsIndependentSet groupTheory := by
  -- A structure on two elements that satisfies two sentences and not a third one.
  have key {φ ψ χ : groupLanguage.Sentence} (h : ∃ e i, ∃ m : Fin 2 → Fin 2 → Fin 2,
      ¬ Sat e i m φ ∧ Sat e i m ψ ∧ Sat e i m χ) (hT : groupTheory ⊆ {φ, ψ, χ}) :
      ¬ (groupTheory \ {φ}) ⊨ᵇ φ := by
    obtain ⟨e, i, m, h₁, h₂, h₃⟩ := h
    let := struct e i m
    refine not_models_of_model (Fin 2) ((Theory.model_iff _).2 fun θ hθ => ?_) h₁
    rcases hT hθ.1 with rfl | rfl | rfl
    · exact absurd rfl hθ.2
    · exact h₂
    · exact h₃
  rintro _ (rfl | rfl | rfl)
  · exact key (ψ := oneMulSentence) (χ := invMulSentence) (by decide +kernel) Subset.rfl
  · exact key (ψ := assocSentence) (χ := invMulSentence) (by decide +kernel)
      (by rintro _ (rfl | rfl | rfl) <;> simp)
  · exact key (ψ := assocSentence) (χ := oneMulSentence) (by decide +kernel)
      (by rintro _ (rfl | rfl | rfl) <;> simp)

end Groups

/-! ### Walks in graphs -/

section Graphs

variable {n : ℕ}

/-- The graph on `n` vertices in which `x < y` are joined if the binary number `m` has the digit
`n x + y`. -/
def graph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj x y := (x < y ∧ m.testBit (n * x + y) = true) ∨ (y < x ∧ m.testBit (n * y + x) = true)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => h.elim (fun h => lt_irrefl x h.1) fun h => lt_irrefl x h.1⟩

instance (m : ℕ) : DecidableRel (graph n m).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The end points of the walks of length `k` that start at `x`. -/
def ends (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : ℕ → Finset (Fin n)
  | 0 => {x}
  | k + 1 => {y | ∃ z ∈ ends G x k, G.Adj z y}

theorem mem_ends {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {x y : Fin n} {k : ℕ} :
    y ∈ ends G x k ↔ ∃ p : G.Walk x y, p.length = k := by
  induction k generalizing y with
  | zero =>
    simp only [ends, Finset.mem_singleton]
    exact ⟨fun h => h ▸ ⟨.nil, rfl⟩, fun ⟨p, hp⟩ => (SimpleGraph.Walk.eq_of_length_eq_zero hp).symm⟩
  | succ k ih =>
    simp only [ends, Finset.mem_filter, Finset.mem_univ, true_and, ih]
    constructor
    · rintro ⟨z, ⟨p, rfl⟩, h⟩
      exact ⟨p.concat h, by simp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | cons h p =>
        obtain ⟨z, q, h', e⟩ := SimpleGraph.Walk.exists_cons_eq_concat h p
        rw [e, SimpleGraph.Walk.length_concat] at hp
        exact ⟨z, ⟨q, by omega⟩, h'⟩

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) (x : Fin 2 → Fin n) :
    Decidable (letI := G.structure; (Graph.walkFormula k).Realize x) :=
  decidable_of_iff (x 1 ∈ ends G (x 0) k) (mem_ends.trans Graph.realize_walkFormula.symm)

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    Decidable (letI := G.structure; Fin n ⊨ Graph.noOddWalk k) :=
  decidable_of_iff (∀ x, x ∉ ends G x (2 * k + 1)) (by
    simp only [Graph.realize_noOddWalk, mem_ends, not_exists])

/-- The edges of a graph on four vertices belong to the digits 1, 2, 3, 6, 7 and 11. -/
def codes : List ℕ := [1, 2, 3, 6, 7, 11].sublists.map fun l => (l.map (2 ^ ·)).sum

-- There are 64 graphs, and different codes give different graphs.
#guard codes.length = 64 && codes.Pairwise fun m m' =>
  ∃ x y, ¬ ((graph 4 m).Adj x y ↔ (graph 4 m').Adj x y)

/-- A graph on four vertices can be coloured with two colours iff it satisfies the first two axioms
for bipartite graphs. A longer closed walk of odd length contains a triangle. -/
theorem colour_iff : ∀ m ∈ codes,
    (∃ c : Fin 4 → Bool, ∀ x y, (graph 4 m).Adj x y → c x ≠ c y) ↔
    (letI := (graph 4 m).structure; Fin 4 ⊨ Graph.noOddWalk 0) ∧
      (letI := (graph 4 m).structure; Fin 4 ⊨ Graph.noOddWalk 1) := by decide +kernel

/-- So these graphs satisfy the whole infinite theory as soon as they satisfy two of its axioms. -/
example (m : ℕ) (hm : m ∈ codes) : letI := (graph 4 m).structure
    Fin 4 ⊨ Graph.bipartite ↔ Fin 4 ⊨ Graph.noOddWalk 0 ∧ Fin 4 ⊨ Graph.noOddWalk 1 := by
  refine Graph.model_bipartite_iff.trans (Iff.trans ⟨?_, ?_⟩ (colour_iff m hm))
  · rintro ⟨c⟩
    exact ⟨fun x => decide (c x = 0), fun x y h he => c.valid h (by
      have : (c x = 0) ↔ (c y = 0) := by simpa using he
      lia)⟩
  · rintro ⟨c, hc⟩
    exact ⟨SimpleGraph.Coloring.mk (fun x => if c x then 0 else 1) fun {x y} h => by
      have := hc x y h
      cases hx : c x <;> cases hy : c y <;> simp_all⟩

/-- Reachability, by growing a set of vertices three times. -/
def reaches (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (x y : Fin 4) : Prop :=
  y ∈ (fun S : Finset (Fin 4) => S ∪ Finset.univ.filter fun z => ∃ w ∈ S, G.Adj w z)^[3] {x}

instance (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (x y : Fin 4) :
    Decidable (reaches G x y) := by unfold reaches; infer_instance

/-- Two of four vertices are connected iff one of the first four formulas for walks holds. For a
fixed number of vertices connectedness can be expressed. -/
example : ∀ m ∈ codes, ∀ x y, reaches (graph 4 m) x y ↔
    ∃ k < 4, (letI := (graph 4 m).structure; (Graph.walkFormula k).Realize ![x, y]) := by
  decide +kernel

-- Of the 64 graphs 38 are connected and 41 are bipartite.
#guard codes.countP (fun m => decide (∀ x y, reaches (graph 4 m) x y)) = 38
#guard codes.countP (fun m : ℕ => decide (
  (letI := (graph 4 m).structure; Fin 4 ⊨ Graph.noOddWalk 0) ∧
  (letI := (graph 4 m).structure; Fin 4 ⊨ Graph.noOddWalk 1))) = 41

end Graphs

end FiniteAxiomatizabilityTest.Exhaustive
