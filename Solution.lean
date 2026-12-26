module

public import Mathlib

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 4096

open scoped BigOperators

namespace Erdos201Exact

noncomputable section

abbrev V (n : ℕ) := Fin n → ℚ

abbrev DualV (n : ℕ) := V n →ₗ[ℚ] ℚ

-- Standard coordinate vectors.

def basisVec {n : ℕ} (i : Fin n) : V n :=
  Pi.single i 1

-- Collision relations.

def collision {n : ℕ} (i j : Fin n) : V n :=
  basisVec i - basisVec j

-- Arithmetic progression relations.
-- The progression length is k + 2.

def apRow {k n : ℕ}
    (p : Fin (k + 2) → Fin n)
    (i : Fin (k + 2)) : V n :=
  basisVec (p i) -
    (basisVec (p 0) +
      (i.val : ℚ) •
        (basisVec (p 1) - basisVec (p 0)))

-- Evaluation against an integer configuration.

def evaluation {n : ℕ}
    (x : Fin n → ℤ) : DualV n where
  toFun v := ∑ i, v i * (x i : ℚ)
  map_add' u v := by
    simp [Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c v := by
    simp [Pi.smul_apply, smul_eq_mul,
      mul_assoc, Finset.mul_sum]

theorem evaluation_basis {n : ℕ}
    (x : Fin n → ℤ) (i : Fin n) :
    evaluation x (basisVec i) = (x i : ℚ) := by
  classical
  simp [evaluation, basisVec,
    Pi.single_apply, ite_mul]

theorem apply_apRow {k n : ℕ}
    (f : DualV n)
    (p : Fin (k + 2) → Fin n)
    (i : Fin (k + 2)) :
    f (apRow p i) =
      f (basisVec (p i)) -
        (f (basisVec (p 0)) +
          (i.val : ℚ) *
            (f (basisVec (p 1)) -
              f (basisVec (p 0)))) := by
  simp [apRow, smul_eq_mul]

theorem evaluation_apRow_iff {k n : ℕ}
    (x : Fin n → ℤ)
    (p : Fin (k + 2) → Fin n)
    (i : Fin (k + 2)) :
    evaluation x (apRow p i) = 0 ↔
      x (p i) =
        x (p 0) + (i.val : ℤ) *
          (x (p 1) - x (p 0)) := by
  rw [apply_apRow]
  simp only [evaluation_basis]
  constructor
  · intro h
    exact_mod_cast (sub_eq_zero.mp h)
  · intro h
    apply sub_eq_zero.mpr
    exact_mod_cast h

-- All possible AP relations on n labelled points.

def allRows (k n : ℕ) : Finset (V n) := by
  classical
  exact
    (Finset.univ :
      Finset ((Fin (k + 2) → Fin n) ×
        Fin (k + 2))).image
          (fun q => apRow q.1 q.2)

theorem apRow_mem_allRows {k n : ℕ}
    (p : Fin (k + 2) → Fin n)
    (i : Fin (k + 2)) :
    apRow p i ∈ allRows k n := by
  classical
  unfold allRows
  exact Finset.mem_image.mpr
    ⟨(p, i), Finset.mem_univ _, rfl⟩

-- All possible collision relations.

def collisionRows (n : ℕ) : Finset (V n) := by
  classical
  exact
    (Finset.univ :
      Finset (Fin n × Fin n)).image
        (fun p => collision p.1 p.2)

theorem collision_mem_rows {n : ℕ}
    (i j : Fin n) :
    collision i j ∈ collisionRows n := by
  classical
  unfold collisionRows
  exact Finset.mem_image.mpr
    ⟨(i, j), Finset.mem_univ _, rfl⟩

-- Rational row space.

def rowSpace {n : ℕ}
    (B : Finset (V n)) : Submodule ℚ (V n) :=
  Submodule.span ℚ (B : Set (V n))

-- A row space is admissible precisely when
-- it forces no two distinct labels to coincide.

def Admissible {n : ℕ}
    (B : Finset (V n)) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    collision i j ∉ rowSpace B

-- Separation from a rational subspace.

theorem separate_row {n : ℕ}
    (W : Submodule ℚ (V n))
    (v : V n) (hv : v ∉ W) :
    ∃ f : DualV n,
      f ∈ W.dualAnnihilator ∧ f v ≠ 0 := by
  classical
  by_contra! h
  apply hv
  have hh : v ∈ W.dualAnnihilator.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    intro f hf
    exact h f hf
  simpa only [
    Subspace.dualAnnihilator_dualCoannihilator_eq
  ] using hh

-- Avoid finitely many hyperplanes simultaneously.

theorem avoid_hyperplanes {n : ℕ}
    (W : Submodule ℚ (V n))
    (S : Finset (V n))
    (hS : ∀ v ∈ S, v ∉ W) :
    ∃ f : DualV n,
      f ∈ W.dualAnnihilator ∧
        ∀ v ∈ S, f v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨0, W.dualAnnihilator.zero_mem,
        by simp⟩
  | @insert a S ha ih =>
      obtain ⟨f, hf, hfS⟩ := ih
        (fun v hv => hS v
          (Finset.mem_insert_of_mem hv))
      obtain ⟨g, hg, hga⟩ :=
        separate_row W a
          (hS a (Finset.mem_insert_self a S))

      let bad : Finset ℚ :=
        (insert a S).image
          (fun v => -f v / g v)

      obtain ⟨t, ht⟩ :=
        Infinite.exists_notMem_finset bad

      refine ⟨f + t • g,
        W.dualAnnihilator.add_mem hf
          (W.dualAnnihilator.smul_mem t hg), ?_⟩

      intro v hv
      change f v + t * g v ≠ 0

      by_cases hz : g v = 0
      · have hvs : v ∈ S := by
          rcases Finset.mem_insert.mp hv with h | h
          · subst v
            exact (hga hz).elim
          · exact h
        simpa [hz] using hfS v hvs
      · intro heq
        apply ht
        apply Finset.mem_image.mpr
        refine ⟨v, hv, ?_⟩
        apply (div_eq_iff hz).2
        linarith

-- Common-denominator clearing for rational points.

theorem clear_denominators {n : ℕ}
    (q : Fin n → ℚ)
    (S : Finset (Fin n)) :
    ∃ c : ℤ, c ≠ 0 ∧
      ∀ i ∈ S, ∃ z : ℤ,
        (z : ℚ) = (c : ℚ) * q i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact ⟨1, by norm_num, by simp⟩
  | @insert a S ha ih =>
      obtain ⟨c, hc, hcS⟩ := ih

      have hd : (q a).den ≠ 0 := (q a).den_nz

      have hdZ : ((q a).den : ℤ) ≠ 0 := by
        exact_mod_cast hd

      have hdQ : ((q a).den : ℚ) ≠ 0 := by
        exact_mod_cast hd

      have hq :
          q a =
            ((q a).num : ℚ) /
              ((q a).den : ℚ) := by
        first
        | simpa using (Rat.cast_def (α := ℚ) (q a))
        | exact Rat.num_div_den.symm
        | exact?

      have he :
          ((q a).den : ℚ) * q a =
            ((q a).num : ℚ) := by
        calc
          ((q a).den : ℚ) * q a =
              ((q a).den : ℚ) *
                (((q a).num : ℚ) /
                  ((q a).den : ℚ)) :=
            congrArg
              (fun z : ℚ => ((q a).den : ℚ) * z) hq
          _ = ((q a).num : ℚ) := by
            field_simp [hdQ] <;> ring

      refine ⟨c * ((q a).den : ℤ),
        mul_ne_zero hc hdZ, ?_⟩

      intro i hi
      rcases Finset.mem_insert.mp hi with h | h

      · subst i
        refine ⟨c * (q a).num, ?_⟩
        push_cast
        rw [mul_assoc, he]

      · obtain ⟨z, hz⟩ := hcS i h
        refine ⟨z * ((q a).den : ℤ), ?_⟩
        push_cast
        rw [hz]
        ring

-- Every admissible row space has an injective
-- integer realization.

theorem realize_admissible {k n : ℕ}
    (B : Finset (V n))
    (hB : Admissible B) :
    ∃ x : Fin n → ℤ,
      Function.Injective x ∧
      ∀ p : Fin (k + 2) → Fin n,
      ∀ i : Fin (k + 2),
        evaluation x (apRow p i) = 0 ↔
          apRow p i ∈ rowSpace B := by
  classical

  let W := rowSpace B

  let tests :=
    ((allRows k n ∪ collisionRows n).filter
      (fun v => v ∉ W))

  obtain ⟨f, hf, havoid⟩ :=
    avoid_hyperplanes W tests
      (fun v hv => (Finset.mem_filter.mp hv).2)

  let q : Fin n → ℚ :=
    fun i => f (basisVec i)

  obtain ⟨c, hc, hclear⟩ :=
    clear_denominators q Finset.univ

  choose x hx using
    (fun i : Fin n =>
      hclear i (Finset.mem_univ i))

  have hcQ : (c : ℚ) ≠ 0 := by
    exact_mod_cast hc

  have hfzero :
      ∀ v ∈ W, f v = 0 :=
    (Submodule.mem_dualAnnihilator f).mp hf

  have hcollision :
      Function.Injective x := by
    intro i j hij
    by_contra hne

    have hmem : collision i j ∈ tests := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_union_right _
        (collision_mem_rows i j), hB i j hne⟩

    have hnonzero := havoid _ hmem

    have heval : f (collision i j) = 0 := by
      simp only [collision, map_sub]
      change q i - q j = 0

      have he : (c : ℚ) * q i =
          (c : ℚ) * q j := by
        rw [← hx i, ← hx j, hij]

      exact sub_eq_zero.mpr
        (mul_left_cancel₀ hcQ he)

    exact hnonzero heval

  refine ⟨x, hcollision, ?_⟩

  intro p i

  have hscale :
      evaluation x (apRow p i) =
        (c : ℚ) * f (apRow p i) := by
    simp only [apply_apRow, evaluation_basis]
    rw [hx (p i), hx (p 0), hx (p 1)]
    simp only [q]
    ring

  constructor
  · intro hz
    by_contra hnot

    have hmem : apRow p i ∈ tests := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_union_left _
        (apRow_mem_allRows p i), hnot⟩

    exact havoid _ hmem
      ((mul_eq_zero.mp
        (hscale.symm.trans hz)).resolve_left hcQ)

  · intro hm
    rw [hscale, hfzero _ hm, mul_zero]

-- The actual finite signature of an integer configuration.

def actualRows {k n : ℕ}
    (x : Fin n → ℤ) : Finset (V n) := by
  classical
  exact (allRows k n).filter
    (fun v => evaluation x v = 0)

theorem actualRows_span_le_ker {k n : ℕ}
    (x : Fin n → ℤ) :
    rowSpace (actualRows (k := k) x) ≤
      (evaluation x).ker := by
  apply Submodule.span_le.mpr
  intro v hv
  apply LinearMap.mem_ker.mpr
  exact (Finset.mem_filter.mp hv).2

theorem actualRows_admissible {k n : ℕ}
    (x : Fin n → ℤ)
    (hx : Function.Injective x) :
    Admissible (actualRows (k := k) x) := by
  intro i j hne hm

  have hz :=
    LinearMap.mem_ker.mp
      (actualRows_span_le_ker (k := k) x hm)

  simp only [collision, map_sub,
    evaluation_basis] at hz

  have he : x i = x j := by
    exact_mod_cast (sub_eq_zero.mp hz)

  exact hne (hx he)

theorem actualRows_exact {k n : ℕ}
    (x : Fin n → ℤ)
    (p : Fin (k + 2) → Fin n)
    (i : Fin (k + 2)) :
    evaluation x (apRow p i) = 0 ↔
      apRow p i ∈
        rowSpace (actualRows (k := k) x) := by
  classical
  constructor
  · intro h
    apply Submodule.subset_span
    apply Finset.mem_filter.mpr
    exact ⟨apRow_mem_allRows p i, h⟩
  · intro h
    exact LinearMap.mem_ker.mp
      (actualRows_span_le_ker (k := k) x h)

-- The progression-free independence number
-- of a finite relation system.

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

theorem independence_congr {k n : ℕ}
    (P Q : V n → Prop)
    (h : ∀ p : Fin (k + 2) → Fin n,
      ∀ i : Fin (k + 2),
        P (apRow p i) ↔ Q (apRow p i)) :
    independenceNumber k n P =
      independenceNumber k n Q := by
  classical
  unfold independenceNumber
  congr 1
  ext T
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hT, hf⟩
    refine ⟨hT, ?_⟩
    rintro ⟨p, hp, hm, hQ⟩
    exact hf ⟨p, hp, hm,
      fun i => (h p i).mpr (hQ i)⟩
  · rintro ⟨hT, hf⟩
    refine ⟨hT, ?_⟩
    rintro ⟨p, hp, hm, hP⟩
    exact hf ⟨p, hp, hm,
      fun i => (h p i).mp (hP i)⟩

-- Original extremal quantity in labelled form.
-- Length k + 2 progressions on n distinct integers.

def tupleScore {k n : ℕ}
    (x : Fin n → ℤ) : ℕ :=
  independenceNumber k n
    (fun v => evaluation x v = 0)

def originalValues (k n : ℕ) : Set ℕ :=
  {m | ∃ x : Fin n → ℤ,
    Function.Injective x ∧
      tupleScore (k := k) x = m}

-- Finite algebraic answer.
-- Only finitely many subsets of allRows are examined.

def rankValues (k n : ℕ) : Finset ℕ := by
  classical
  exact
    ((allRows k n).powerset.filter Admissible).image
      (fun B =>
        independenceNumber k n
          (fun v => v ∈ rowSpace B))

-- Every original integer configuration produces
-- an admissible finite relation system, and vice versa.

theorem exact_value_sets (k n : ℕ) :
    originalValues k n =
      (rankValues k n : Set ℕ) := by
  classical
  ext m
  constructor

  · rintro ⟨x, hx, hm⟩
    change m ∈ rankValues k n
    unfold rankValues
    apply Finset.mem_image.mpr

    let B := actualRows (k := k) x

    refine ⟨B, ?_, ?_⟩

    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · exact Finset.filter_subset _ _
      · exact actualRows_admissible
          (k := k) x hx

    · have he :=
        independence_congr
          (k := k) (n := n)
          (fun v => evaluation x v = 0)
          (fun v => v ∈ rowSpace B)
          (actualRows_exact (k := k) x)
      exact he.symm.trans hm

  · intro hm
    change m ∈ rankValues k n at hm
    unfold rankValues at hm
    obtain ⟨B, hB, hscore⟩ :=
      Finset.mem_image.mp hm

    have hgood :=
      (Finset.mem_filter.mp hB).2

    obtain ⟨x, hx, hexact⟩ :=
      realize_admissible (k := k) B hgood

    refine ⟨x, hx, ?_⟩

    have he :=
      independence_congr
        (k := k) (n := n)
        (fun v => evaluation x v = 0)
        (fun v => v ∈ rowSpace B)
        hexact

    exact he.trans hscore

-- Exact finite-array formula for all k >= 2 and n.
-- For k = 0 and k = 1, nontrivial AP-free subsets
-- impose no restriction.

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

theorem exact_formula (k n : ℕ) :
    answer k n = G k n := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [answer, G]
      rw [exact_value_sets]

theorem erdos_201_labelled :
    answer = G := by
  funext k n
  exact exact_formula k n

end

end Erdos201Exact

#print axioms Erdos201Exact.separate_row
#print axioms Erdos201Exact.avoid_hyperplanes
#print axioms Erdos201Exact.clear_denominators
#print axioms Erdos201Exact.realize_admissible
#print axioms Erdos201Exact.actualRows_exact
#print axioms Erdos201Exact.exact_value_sets
#print axioms Erdos201Exact.erdos_201_labelled
