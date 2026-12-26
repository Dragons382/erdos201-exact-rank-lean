module

public import Mathlib

@[expose] public section


/-!
# Exact finite rank formula for an extremal
arithmetic-progression problem

A labelled formulation of the finite-value question
in Erdos Problem 201.

The theorem replaces the unrestricted integer
configuration space with finite rational row systems.
It does not establish the asymptotic ratio conjecture.
-/

open scoped BigOperators

namespace Erdos201Exact

noncomputable section

abbrev V (n : ℕ) := Fin n → ℚ

abbrev DualV (n : ℕ) := V n →ₗ[ℚ] ℚ

def basisVec {n : ℕ} (i : Fin n) : V n :=
  Pi.single i 1

def collision {n : ℕ} (i j : Fin n) : V n :=
  basisVec i - basisVec j

def apRow {k n : ℕ}
    (p : Fin (k + 2) → Fin n)
    (i : Fin (k + 2)) : V n :=
  basisVec (p i) -
    (basisVec (p 0) +
      (i.val : ℚ) •
        (basisVec (p 1) - basisVec (p 0)))

def evaluation {n : ℕ}
    (x : Fin n → ℤ) : DualV n where
  toFun v := ∑ i, v i * (x i : ℚ)
  map_add' u v := by
    simp [Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c v := by
    simp [Pi.smul_apply, smul_eq_mul,
      mul_assoc, Finset.mul_sum]

def allRows (k n : ℕ) : Finset (V n) := by
  classical
  exact
    (Finset.univ :
      Finset ((Fin (k + 2) → Fin n) ×
        Fin (k + 2))).image
          (fun q => apRow q.1 q.2)

def rowSpace {n : ℕ}
    (B : Finset (V n)) : Submodule ℚ (V n) :=
  Submodule.span ℚ (B : Set (V n))

def Admissible {n : ℕ}
    (B : Finset (V n)) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    collision i j ∉ rowSpace B

def independenceNumber (k n : ℕ)
    (P : V n → Prop) : ℕ := by
  classical
  exact
    ((Finset.univ : Finset (Fin n)).powerset.filter
      (fun T =>
        ¬ ∃ p : Fin (k + 2) → Fin n,
          Function.Injective p ∧
          (∀ i, p i ∈ T) ∧
          ∀ i, P (apRow p i))).sup Finset.card

def tupleScore {k n : ℕ}
    (x : Fin n → ℤ) : ℕ :=
  independenceNumber k n
    (fun v => evaluation x v = 0)

def originalValues (k n : ℕ) : Set ℕ :=
  {m | ∃ x : Fin n → ℤ,
    Function.Injective x ∧
      tupleScore (k := k) x = m}

def rankValues (k n : ℕ) : Finset ℕ := by
  classical
  exact
    ((allRows k n).powerset.filter Admissible).image
      (fun B =>
        independenceNumber k n
          (fun v => v ∈ rowSpace B))

def G (k n : ℕ) : ℕ :=
  match k with
  | 0 => n
  | 1 => n
  | k + 2 => sInf (originalValues k n)

def answer (k n : ℕ) : ℕ :=
  match k with
  | 0 => n
  | 1 => n
  | k + 2 => sInf (rankValues k n : Set ℕ)

theorem realize_admissible {k n : ℕ}
    (B : Finset (V n))
    (hB : Admissible B) :
    ∃ x : Fin n → ℤ,
      Function.Injective x ∧
      ∀ p : Fin (k + 2) → Fin n,
      ∀ i : Fin (k + 2),
        evaluation x (apRow p i) = 0 ↔
          apRow p i ∈ rowSpace B := by
  sorry

theorem exact_value_sets (k n : ℕ) :
    originalValues k n =
      (rankValues k n : Set ℕ) := by
  sorry

theorem erdos_201_labelled :
    answer = G := by
  sorry

end

end Erdos201Exact
