# Erdős Problem 201 — Exact Finite Rank Formula

A Lean formalization of a finite-dimensional algebraic
characterization of the labelled arithmetic-progression
extremal function associated with Erdős Problem 201.

## Main results

- `Erdos201Exact.realize_admissible`

  Every admissible rational relation space has an
  injective integer realization with exactly the
  prescribed arithmetic-progression relations.

- `Erdos201Exact.exact_value_sets`

  The set of possible extremal values over unrestricted
  integer configurations equals the finite set obtained
  from admissible rational row systems.

- `Erdos201Exact.erdos_201_labelled`

  The finite rank formula equals the labelled extremal
  function for every progression length and cardinality,
  under the stated nontrivial-progression convention.

## Method

The proof uses rational subspace separation, simultaneous
finite hyperplane avoidance, denominator clearing, and
finite enumeration of linear relation systems.

The finite answer does not quantify over arbitrary
integer configurations.

## Local verification

The original V002 proof was checked locally by the
maintainer, with seven clean axiom audits and a reported
elapsed time of seven seconds.

Permitted axioms:

- propext
- Classical.choice
- Quot.sound

Independent Palomar verification is requested.

## Scope and limitations

This result concerns the exact finite-value problem in
a labelled formulation associated with Erdős Problem 201.

The direct formal equivalence to the upstream Google
DeepMind definition remains to be proved.

The sharp coordinate compression bound discussed during
research is not included in this certification.

No asymptotic equivalence between R_3(N) and G_3(N),
efficient complexity bound, or established research
priority is claimed.

The finite enumeration is expressed noncomputably in
Lean; its mathematical interpretation uses finite
rational linear-algebra tests.

## References

- https://www.erdosproblems.com/201
- Erdős, A Survey of Problems in Combinatorial Number
  Theory, Annals of Discrete Mathematics 6 (1980),
  pp. 89–115, especially p. 109.
- Komlós, Sulyok and Szemerédi, Linear Problems in
  Combinatorial Number Theory (1975).
- Konyagin and Lev, Combinatorics and Linear Algebra
  of Freiman's Isomorphism (2000).

## Reproduction

    lake exe cache get
    lake build
    lake env lean Solution.lean

Challenge.lean contains the deliberate proof holes used
by Comparator. The proof in Solution.lean is intended
to contain no such holes.

## Authorship

Humza Anwar — human-directed, AI-assisted mathematical
research and formal proof development.

License: Apache-2.0.
