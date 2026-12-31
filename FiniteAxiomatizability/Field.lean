/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FiniteAxiomatizability.Axiomatizable
public import Mathlib.Data.Nat.Nth
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed

/-!
# The characteristic of fields

A field has characteristic zero if and only if it satisfies the axioms `p ≠ 0` for all prime numbers
`p`. No finite number of sentences is enough. The same holds for algebraically closed fields, here
as a consequence of the Lefschetz principle. The fields of positive characteristic cannot be
described by a theory at all.

The theories `Theory.fieldOfChar` and `Theory.ACF`, the completeness of the latter and the Lefschetz
principle are from Mathlib.

## Main results

* `not_finitelyAxiomatizable_fieldOfChar_zero`, `not_finitelyAxiomatizable_ACF_zero`
* `finitelyAxiomatizable_fieldOfChar`: for a prime number `p` one axiom is enough.
* `not_exists_theory_posChar`

## References

* D. Marker, *Model Theory: An Introduction*, Springer, 2002
* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd edition, North-Holland, 1990
-/

@[expose] public section

namespace FiniteAxiomatizability

open FirstOrder Language Theory Set Field Ring

/-- The axioms of fields are finite in number. -/
theorem finite_field : Theory.field.Finite := by
  refine (List.finite_toSet ([.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc, .mulComm, .oneMul,
    .existsInv, .leftDistrib, .existsPairNE].map FieldAxiom.toSentence)).subset ?_
  rintro _ ⟨a, rfl⟩
  exact List.mem_map_of_mem (by cases a <;> simp)

/-- The fields of characteristic zero are not finitely axiomatisable. -/
theorem not_finitelyAxiomatizable_fieldOfChar_zero :
    ¬ FinitelyAxiomatizable (Theory.fieldOfChar 0) := by
  -- Number the axioms by the prime numbers in increasing order.
  have h : Theory.fieldOfChar 0 =
      Theory.field ∪ range fun n => (eqZero (Nat.nth Nat.Prime n)).not := by
    rw [Theory.fieldOfChar, ite_eq_left rfl,
      ← Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime, ← range_comp]
    rfl
  rw [h]
  refine not_finitelyAxiomatizable_union_range.{0, 0, 0} fun n => ?_
  have hp : ∀ k, (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have : Fact (Nat.nth Nat.Prime n).Prime := ⟨hp n⟩
  let _ := compatibleRingOfRing (ZMod (Nat.nth Nat.Prime n))
  refine ⟨.of _ (ZMod (Nat.nth Nat.Prime n)), fun k hk => ?_, n, fun h => ?_⟩
  · refine (Sentence.realize_not _).2 (mt (realize_eqZero (K := ZMod _) _ _).1 ?_)
    rw [ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq (hp n) (hp k)]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime hk).ne'
  · refine (Sentence.realize_not _).1 h ((realize_eqZero (K := ZMod _) _ _).2 ?_)
    exact ZMod.natCast_self _

/-- For every other characteristic a finite number of axioms is enough. -/
theorem finitelyAxiomatizable_fieldOfChar {p : ℕ} (hp : p ≠ 0) :
    FinitelyAxiomatizable (Theory.fieldOfChar p) := by
  refine finitelyAxiomatizable_of_finite ?_
  rw [Theory.fieldOfChar, ite_eq_right hp]
  refine finite_field.union ?_
  split_ifs <;> exact finite_singleton _

/-- The algebraically closed fields of characteristic zero are not finitely axiomatisable. By the
Lefschetz principle a single sentence that axiomatises them would hold in the algebraically closed
fields of some prime characteristic. -/
theorem not_finitelyAxiomatizable_ACF_zero : ¬ FinitelyAxiomatizable (Theory.ACF 0) := by
  rw [finitelyAxiomatizable_iff_exists_sentence]
  rintro ⟨φ, h⟩
  have h1 := ACF_zero_realize_iff_infinite_ACF_prime_realize.1 (h.1 φ rfl)
  obtain ⟨⟨p, hp⟩, hφ⟩ := h1.nonempty
  obtain ⟨M⟩ := ACF_isSatisfiable (.inl hp)
  have hM : M ⊨ Theory.ACF 0 :=
    (h.model_iff M).2 (Theory.model_singleton_iff.2 (ModelsBoundedFormula.realize_sentence hφ M))
  -- The characteristic would be both `0` and `p`.
  have h2 : eqZero p ∈ Theory.ACF p := by
    refine .inl (.inr ?_)
    rw [ite_eq_right hp.ne_zero, ite_eq_left hp]
    rfl
  have h3 : (eqZero p).not ∈ Theory.ACF 0 := by
    refine .inl (.inr ?_)
    rw [ite_eq_left rfl]
    exact ⟨p, hp, rfl⟩
  exact (Sentence.realize_not M).1 (hM.realize_of_mem _ h3)
    ((inferInstance : M ⊨ Theory.ACF p).realize_of_mem _ h2)

/-- Among the fields, those of positive characteristic cannot be described by a first-order theory
in the language of rings. -/
theorem not_exists_theory_posChar : ¬ ∃ T : Language.ring.Theory,
    ∀ (K : Type) [Field K] [CompatibleRing K], K ⊨ T ↔ ∃ p, p.Prime ∧ CharP K p := by
  rintro ⟨T, hT⟩
  -- By compactness there is a model of characteristic zero.
  have hs : (T ∪ Theory.fieldOfChar 0).IsSatisfiable := by
    refine isSatisfiable_iff_isFinitelySatisfiable.2 fun T₀ hT₀ => ?_
    have hex : ∀ φ ∈ T₀, ∃ q, φ ∈ T ∪ Theory.field ∨ q.Prime ∧ φ = (eqZero q).not := fun φ hφ => by
      rcases hT₀ hφ with h | h | h
      · exact ⟨0, .inl (.inl h)⟩
      · exact ⟨0, .inl (.inr h)⟩
      · rw [ite_eq_left rfl] at h
        obtain ⟨q, hq, rfl⟩ := h
        exact ⟨q, .inr ⟨hq, rfl⟩⟩
    choose! g hg using hex
    obtain ⟨n, hn⟩ := (T₀.finite_toSet.image g).bddAbove
    obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
    have : Fact p.Prime := ⟨hp⟩
    let _ := compatibleRingOfRing (ZMod p)
    have h1 : ZMod p ⊨ T ∪ Theory.field :=
      Theory.model_union_iff.2 ⟨(hT (ZMod p)).2 ⟨p, hp, inferInstance⟩, inferInstance⟩
    have : ZMod p ⊨ (T₀ : Language.ring.Theory) := (Theory.model_iff _).2 fun φ hφ => by
      rcases hg φ hφ with h | ⟨hq, h⟩
      · exact h1.realize_of_mem φ h
      · rw [h, Sentence.realize_not, Sentence.Realize, realize_eqZero, ZMod.natCast_eq_zero_iff,
          Nat.prime_dvd_prime_iff_eq hp hq]
        have : g φ ≤ n := hn ⟨φ, hφ, rfl⟩
        lia
    exact Theory.Model.isSatisfiable (ZMod p)
  obtain ⟨M⟩ := hs
  have hM := Theory.model_union_iff.1 M.is_model
  have hF : M ⊨ Theory.field := hM.2.mono subset_union_left
  let _ := fieldOfModelField M
  let _ := compatibleRingOfModelField M
  obtain ⟨p, hp, h⟩ := (hT M).1 hM.1
  have := hM.2
  have h0 : CharP M 0 := charP_of_model_fieldOfChar 0 M
  exact hp.ne_zero (CharP.eq M h h0)

end FiniteAxiomatizability
