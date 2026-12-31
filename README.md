# finite-axiomatizability

[![CI](https://github.com/moenarch-research/finite-axiomatizability/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/finite-axiomatizability/actions/workflows/ci.yml)

Independence and finite axiomatisability in first-order model theory, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/finite-axiomatizability/)** · [all definitions and theorems](https://moenarch-research.github.io/finite-axiomatizability/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`FiniteAxiomatizability.Independence`](FiniteAxiomatizability/Independence.lean) | independence of a sentence and the method of two models; complete theories; every finite and every countable theory has an independent set of axioms |
| [`FiniteAxiomatizability.Axiomatizable`](FiniteAxiomatizability/Axiomatizable.lean) | a theory that is equivalent to a finite one is equivalent to a finite subset of itself; compactness for formulas with free variables; elementary and basic elementary classes |
| [`FiniteAxiomatizability.Cardinality`](FiniteAxiomatizability/Cardinality.lean) | in every language: the infinite structures are axiomatisable but not finitely; the finite structures are not axiomatisable, and neither are the countable ones |
| [`FiniteAxiomatizability.Order`](FiniteAxiomatizability/Order.lean) | chains and well-foundedness; well-orders and Dedekind complete orders are not axiomatisable among the linear orders |
| [`FiniteAxiomatizability.Group`](FiniteAxiomatizability/Group.lean) | the language of groups; torsion-free and divisible groups are axiomatisable but not finitely, also among the abelian groups; torsion groups are not axiomatisable |
| [`FiniteAxiomatizability.Field`](FiniteAxiomatizability/Field.lean) | characteristic zero is not finitely axiomatisable, also for algebraically closed fields; positive characteristic is not axiomatisable |
| [`FiniteAxiomatizability.Graph`](FiniteAxiomatizability/Graph.lean) | connected graphs are not axiomatisable among the graphs of all cardinalities; bipartite graphs are axiomatisable but not finitely |

For example:

```lean
theorem independent_iff_exists_models : Independent T φ ↔
    (∃ M : ModelType.{u, v, max u v} T, M ⊨ φ) ∧ ∃ N : ModelType.{u, v, max u v} T, ¬ N ⊨ φ

theorem finitelyAxiomatizable_iff_exists_subset :
    FinitelyAxiomatizable T ↔ ∃ T₀ ⊆ T, T₀.Finite ∧ Equivalent T T₀

theorem Graph.not_exists_theory_connected : ¬ ∃ T : Language.graph.Theory,
    ∀ (V : Type) [Nonempty V] (G : SimpleGraph V),
      (letI := G.structure; V ⊨ T) ↔ G.Connected
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "FiniteAxiomatizability"
git = "https://github.com/moenarch-research/finite-axiomatizability"
rev = "v0.1.0"
```

Then `import FiniteAxiomatizability`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Languages, structures, theories and compactness are those of Mathlib. So are the theories of fields and algebraically closed fields of a given characteristic, the Lefschetz principle, the completeness of the theory of dense linear orders without end points, the theory of the infinite structures and the Löwenheim–Skolem theorem. Consequence is semantic: `T ⊨ᵇ φ` says that `φ` holds in all models of `T`. There is no proof calculus here, so independence means that neither a sentence nor its negation is a consequence. Structures are nonempty.

“Not axiomatisable” means that no first-order theory in the given language has exactly these models. Second-order axioms and theories with further symbols are not excluded. The results on orders, groups, fields and graphs are stated for structures in `Type`, which gives them for every larger universe. An elementary class is a class of structures in one fixed universe.

The theorems on orders, groups, fields and graphs are about structures of all cardinalities. They say nothing about finite structures alone. For example, that connectedness is not definable among the finite graphs needs another method, Ehrenfeucht–Fraïssé games, and is not covered.

The language of groups is defined here, because Mathlib has none. For orders, rings and graphs the languages of Mathlib are used.

That every theory, countable or not, is equivalent to an independent set of axioms is a theorem of Reznikoff. Only the countable case is proved here.

Also not covered: incompleteness and undecidability, and theories that are not finitely axiomatisable for proof-theoretic reasons, such as Peano arithmetic and set theory.

## Related work

* Mathlib’s `ModelTheory` contains the foundations used here, listed under Scope.
* [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) shows with countermodels that axioms of the weak arithmetic R₀ are independent. [FormalizedFormalLogic/AlphaCentauri](https://github.com/FormalizedFormalLogic/AlphaCentauri) proves that arithmetic with induction for open formulas is not finitely axiomatisable.
* [VladimirReshetnikov/ProveIt](https://github.com/VladimirReshetnikov/ProveIt) reduces the statement that Peano arithmetic is not finitely axiomatisable to one about its finite parts.
* [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) proves that classical mereology has no first-order axioms.

These projects are about arithmetic or a single theory. This library is about the general method by compactness and its use for orders, groups, fields and graphs.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests show, among others, that the commutative law is independent of the axioms of groups and that density is independent of the axioms of linear orders.

## References

* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd edition, North-Holland, 1990
* R. Diestel, *Graph Theory*, 5th edition, Springer, 2017
* H.-D. Ebbinghaus and J. Flum, *Finite Model Theory*, Springer, 1995
* H.-D. Ebbinghaus, J. Flum and W. Thomas, *Mathematical Logic*, 2nd edition, Springer, 1994
* W. Hodges, *Model Theory*, Cambridge University Press, 1993
* D. Marker, *Model Theory: An Introduction*, Springer, 2002
* I. Reznikoff, *Tout ensemble de formules de la logique classique est équivalent à un ensemble indépendant*, Comptes rendus de l’Académie des sciences 260 (1965), 2385–2388

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
