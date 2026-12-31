/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FiniteAxiomatizability

/-!
# Two buses

A school class goes on a trip in two buses. Some pairs of children must not sit in the same bus. Is
there a way to divide the class?

Three children who cannot stand each other are a problem: two of them end up in the same bus. Five
children in a ring, where each one cannot stand the next, are a problem too.

```figure
a (1,0) "A"
b (2,0.7) "B"
c (1.6,1.6) "A"
d (0.4,1.6) "B"
e (0,0.7) "?" .mark
a -- b
b -- c
c -- d
d -- e .dashed
e -- a .dashed
caption: A line joins two children who must go in different buses, A and B. Going round the ring the
buses alternate. The fifth child has a neighbour in each bus.
```

With an even ring it works. In general, two buses are enough exactly if there is no round trip along
the lines with an odd number of steps. So we can describe the good classes by rules that do not
mention the buses at all: *no round trip with 3 steps, no round trip with 5 steps, no round trip
with 7 steps, …*

This list never ends. Is that our fault? Could a clever person find a finite list of rules that says
the same? The subject of this library is what can be said with axioms, and how many it takes.
-/

namespace FiniteAxiomatizabilityTest.Tour

open FirstOrder Language FiniteAxiomatizability

/-!
# A language with a single word

The answer depends on what a rule may look like. Here rules are sentences of **first-order logic**.
They may say "for every child", "there is a child", "and", "or", "not" and "equal", and they may use
the word "is joined to". They may not speak about sets of children, or about a division into buses.

A set of such sentences is a **theory**, and its members are called axioms. A structure in which all
of them are true is a **model** of the theory. In Lean, `V ⊨ T` says that `V` is a model of `T`.

Our endless list is the theory `Graph.bipartite`. The sentence `Graph.noOddWalk n` says that there
is no round trip with `2 n + 1` steps. The models are the classes that fit into two buses:
-/

example {V : Type} (G : SimpleGraph V) :
    (letI := G.structure; V ⊨ Graph.bipartite) ↔ G.Colorable 2 :=
  Graph.model_bipartite_iff

/-!
# Every finite list has a hole

Look at the ring of five again. It has no round trip with 1 or 3 steps, because an odd round trip
must go all the way round. It breaks only the rule about 5 steps. The number 5 can be replaced by
any larger odd number: a ring of 101 children obeys the first fifty rules and breaks the next.
-/

theorem ring_of_five : (letI := (SimpleGraph.cycleGraph 5).structure;
    Fin 5 ⊨ Graph.noOddWalk 0 ∧ Fin 5 ⊨ Graph.noOddWalk 1 ∧
      ¬ Fin 5 ⊨ Graph.noOddWalk 2) := by
  have h : ∀ n < 2, (letI := (SimpleGraph.cycleGraph 5).structure;
      Fin 5 ⊨ Graph.noOddWalk n) :=
    fun n hn => Graph.realize_noOddWalk.2 fun x p hp => by
      have := Graph.le_length_of_odd p ⟨n, hp⟩
      lia
  refine ⟨h 0 (by lia), h 1 (by lia), fun h' => ?_⟩
  have hadj : ∀ x : Fin 5, (SimpleGraph.cycleGraph 5).Adj x (x + 1) := by
    intro x; rw [SimpleGraph.cycleGraph_adj]; revert x; decide
  exact Graph.realize_noOddWalk.1 h' 0
    (.cons (hadj 0) (.cons (hadj 1) (.cons (hadj 2) (.cons (hadj 3)
      (.cons (hadj 4) .nil))))) rfl

/-!
So no finite part of our list is enough. But perhaps a finite list of quite different sentences is?
It is not. If a theory can be replaced by finitely many sentences of any kind, then finitely many of
its own axioms are already enough:
-/

example {L : Language} {T : L.Theory} :
    FinitelyAxiomatizable T ↔ ∃ T₀ ⊆ T, T₀.Finite ∧ Equivalent T T₀ :=
  finitelyAxiomatizable_iff_exists_subset

example : ¬ FinitelyAxiomatizable Graph.bipartite :=
  Graph.not_finitelyAxiomatizable_bipartite

/-!
# What no list can say

Some things cannot be said even with infinitely many axioms. "There are at least 10 elements" is a
sentence: there are ten things, no two of them equal. With one such sentence for each number we can
say that a structure is infinite. But no theory, of whatever length, says that it is finite.

The reason is the **compactness theorem**: if every finite part of a list of axioms has a model,
then the whole list has one. Suppose that a theory has models with more than 10, more than 100, more
than any number of elements. Then every finite part of the list "the theory, at least 1, at least 2,
at least 3, …" has a model. So the whole list has one, and that model is infinite.
-/

example {L : Language.{0, 0}} {T : L.Theory}
    (h : ∀ n : ℕ, ∃ M : Theory.ModelType.{0, 0, 0} T, n ≤ Cardinal.mk M) :
    ∃ M : Theory.ModelType.{0, 0, 0} T, Infinite M :=
  exists_infinite_model h

/-!
The same happens to the word "connected". In a network, "`x` reaches `y` in at most three steps" can
be said, and likewise for each other number. "`x` reaches `y` in some number of steps" cannot. No
theory about "is joined to" has exactly the connected networks as its models:
-/

example : ¬ ∃ T : Language.graph.Theory,
    ∀ (V : Type) [Nonempty V] (G : SimpleGraph V),
      (letI := G.structure; V ⊨ T) ↔ G.Connected :=
  Graph.not_exists_theory_connected

/-!
This is a statement about all networks, finite and infinite. Whether a sentence could single out the
connected ones among the *finite* networks is a different question. The answer is also no, but it
needs another method, which is not in this library.

# Two models leave a question open

Take the usual axioms for an order: any two things can be compared, and so on. Is there always
something between two different things? The axioms do not decide it. Among the fractions there is,
for example 1/2 between 0 and 1. Among the whole numbers there is nothing between 0 and 1. Both obey
the axioms, so neither the statement nor its negation follows from them. It is **independent**.
-/

example : Independent Language.order.linearOrderTheory
    Language.order.denselyOrderedSentence := by
  let _ := orderStructure ℚ
  let _ := orderStructure ℤ
  have := orderedStructure_orderStructure ℚ
  have := orderedStructure_orderStructure ℤ
  refine independent_of_models ℚ ℤ inferInstance inferInstance
    (realize_denselyOrdered_iff.2 inferInstance) fun h => ?_
  obtain ⟨x, h1, h2⟩ := (realize_denselyOrdered_iff.1 h).dense 0 1 one_pos
  lia

/-!
Two models always suffice for this: if a sentence is independent, there is a model in which it holds
and one in which it fails (`independent_iff_exists_models`).

Sometimes two very different models agree on everything. The real numbers fill the gaps that the
fractions leave, for example at the square root of 2. But no first-order sentence about the order
alone can tell the two apart:
-/

example : (letI := orderStructure ℚ; letI := orderStructure ℝ;
    ℚ ≅[Language.order] ℝ) :=
  rat_elementarilyEquivalent_real

/-!
# How many axioms does it take?

The library answers the question for several classes. "No" in both columns means that no theory in
the usual language for these structures describes them.

| Class | Finitely many axioms | Any number of axioms |
| --- | --- | --- |
| groups | yes | yes |
| fields of characteristic 5 | yes | yes |
| fields of characteristic 0 | no | yes |
| graphs with two colours | no | yes |
| groups without torsion | no | yes |
| infinite structures | no | yes |
| finite structures | no | no |
| connected graphs | no | no |
| well-orders, among the linear orders | no | no |
| torsion groups, among the groups | no | no |

A group has no torsion if no element except the neutral one gives the neutral one when it is
combined with itself often enough. In a torsion group every element does. Fields of characteristic 0
are those in which 1 + 1 + … + 1 is never 0, as for the fractions.
-/

example : ¬ FinitelyAxiomatizable (Theory.fieldOfChar 0) :=
  not_finitelyAxiomatizable_fieldOfChar_zero

end FiniteAxiomatizabilityTest.Tour
