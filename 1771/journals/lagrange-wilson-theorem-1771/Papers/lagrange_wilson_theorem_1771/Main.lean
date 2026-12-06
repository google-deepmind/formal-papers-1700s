/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-!
# Lagrange (1771): Demonstration of a New Theorem Concerning Prime Numbers

Formalization of Joseph-Louis Lagrange's 1771 Berlin Academy memoir
*Démonstration d'un Théorème nouveau concernant les nombres premiers*
(Œuvres de Lagrange, Tome III, pp. 425–438).

## Contents
- **Section 2 (Lemma 2)**: Polynomial expansion `(x + 1)(x + 2)⋯(x + n - 1)` and recurrence
  for its coefficients `A', A'', ..., A^(n-1)`.
- **Section 3 (Corollary 3)**: Elementary symmetric polynomial interpretation and
  `A^(n-1) = (n - 1)!`.
- **Section 4 (Theorem 4)**: For prime `n`, `n ∣ A^(k)` for `1 ≤ k ≤ n - 2` and
  `n ∣ A^(n-1) + 1`.
- **Section 5 (Corollary I)**: Wilson's Theorem, the general polynomial congruence
  `∏_{j=1}^{n-1} (x + j) ≡ x^(n-1) - 1 (mod n)`, and Fermat's Little Theorem deduced from it.
- **Section 6 (Corollary II)**: Folded Wilson congruences `k! (n - 1 - k)! + (-1)^k ≡ 0 (mod n)`,
  explicit sum of two squares divisible by `4m + 1`, and `(2m - 1)! ± 1` divisible by `4m - 1`.
- **Section 7 (Remark I)**: Converse of Wilson's Theorem and primality criteria for odd `n`,
  `4m + 1`, and `4m - 1`.
- **Section 8 (Remark II)**: Finite-difference identity for `m!` and Lagrange's second proof
  of Wilson's Theorem from Fermat's Little Theorem.
- **Section 9 (Remark III)**: Waring's theorems on primes in arithmetic progression (lengths
  3, 5, 7, and the general primorial theorem).
-/

public section

namespace Papers.lagrange_wilson_theorem_1771

open scoped Nat BigOperators

/-! ### Section 2: Lemma — Lagrange's Polynomial and Coefficient Recurrence -/

/-- The rising product polynomial `(x + 1)(x + 2)⋯(x + n - 1)` over `ℕ` (Section 2). -/
@[expose] noncomputable def lagrangePoly (n : ℕ) : Polynomial ℕ :=
  ∏ i ∈ Finset.Ico 1 n, (Polynomial.X + Polynomial.C i)

/-- The coefficient `A^(k)` of `x^(n - 1 - k)` in `(x + 1)(x + 2)⋯(x + n - 1)` (Section 2). -/
@[expose] noncomputable def lagrangeCoeff (n k : ℕ) : ℕ :=
  if k ≤ n - 1 then (lagrangePoly n).coeff (n - 1 - k) else 0

/-- The polynomial `lagrangePoly n` has degree `n - 1` for `n ≥ 1` (Section 2). -/
lemma lagrangePoly_natDegree (n : ℕ) (_hn : 1 ≤ n) :
    (lagrangePoly n).natDegree = n - 1 := by
  unfold lagrangePoly
  rw [Polynomial.natDegree_prod]
  · simp_rw [Polynomial.natDegree_X_add_C]
    simp
  · intro i _
    exact (Polynomial.monic_X_add_C i).ne_zero

/-- Expansion of `lagrangePoly n` in terms of `lagrangeCoeff n j` (Section 2). -/
lemma lagrangePoly_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    lagrangePoly n =
      ∑ j ∈ Finset.range n, Polynomial.C (lagrangeCoeff n j) * Polynomial.X ^ (n - 1 - j) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (lagrangePoly n)]
  rw [lagrangePoly_natDegree n hn, Nat.sub_add_cancel hn,
    ← Finset.sum_range_reflect
      (fun i => Polynomial.C ((lagrangePoly n).coeff i) * Polynomial.X ^ i) n]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [lagrangeCoeff, ite_eq_left (by omega)]

/-- The polynomial shift identity `(x + n) P_n(x) = (x + 1) P_n(x + 1)` (Section 2). -/
theorem lemma_2_shift_identity (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial.X + Polynomial.C n) * lagrangePoly n =
      (Polynomial.X + 1) * (lagrangePoly n).comp (Polynomial.X + 1) := by
  unfold lagrangePoly
  have h1 : (Polynomial.X + Polynomial.C n) * ∏ i ∈ Finset.Ico 1 n, (Polynomial.X
      + Polynomial.C i) =
      ∏ i ∈ Finset.Ico 1 (n + 1), (Polynomial.X + Polynomial.C i) := by
    rw [Finset.prod_Ico_succ_top hn, mul_comm]
  have h2 : (∏ i ∈ Finset.Ico 1 n, (Polynomial.X + Polynomial.C i)).comp (Polynomial.X + 1) =
      ∏ i ∈ Finset.Ico 2 (n + 1), (Polynomial.X + Polynomial.C i) := by
    rw [Polynomial.prod_comp]
    have hcomp : ∀ i : ℕ, (Polynomial.X + Polynomial.C i).comp (Polynomial.X + 1) =
        Polynomial.X + Polynomial.C (1 + i) := by
      intro i
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_one,
        add_assoc]
    simp_rw [hcomp]
    simpa using Finset.prod_Ico_add (fun i => Polynomial.X + Polynomial.C i) 1 n 1
  rw [h1, h2]
  have h3 := Finset.prod_eq_prod_Ico_succ_bot (f := fun i => Polynomial.X + Polynomial.C i)
    (show 1 < n + 1 by omega)
  simpa using h3

/-- Coefficient of `x^(n - 1 - k)` on the left-hand side `(x + n) P_n(x)` (Section 2). -/
lemma coeff_lhs_shift (n k : ℕ) (hn : 1 ≤ n) (_hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    ((Polynomial.X + Polynomial.C n) * lagrangePoly n).coeff (n - 1 - k) =
      n * lagrangeCoeff n k + lagrangeCoeff n (k + 1) := by
  rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  simp only [lagrangeCoeff, hkn, ↓reduceIte]
  by_cases h : k + 1 ≤ n - 1
  · simp only [h, ↓reduceIte]
    have hX : (Polynomial.X * lagrangePoly n).coeff (n - 1 - k) =
        (lagrangePoly n).coeff (n - 1 - (k + 1)) := by
      rw [show n - 1 - k = (n - 1 - (k + 1)) + 1 by omega, Polynomial.coeff_X_mul]
    rw [hX, add_comm]
  · simp only [h, ↓reduceIte, add_zero]
    have hX : (Polynomial.X * lagrangePoly n).coeff (n - 1 - k) = 0 := by
      rw [show n - 1 - k = 0 by omega, Polynomial.coeff_X_mul_zero]
    rw [hX, zero_add]

/-- Coefficient of `x^(n - 1 - k)` on the right-hand side `(x + 1) P_n(x + 1)` (Section 2). -/
lemma coeff_rhs_shift (n k : ℕ) (hn : 1 ≤ n) (_hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    ((Polynomial.X + 1) * (lagrangePoly n).comp (Polynomial.X + 1)).coeff (n - 1 - k) =
      lagrangeCoeff n (k + 1) + (n - k) * lagrangeCoeff n k +
        ∑ j ∈ Finset.range k, (n - j).choose (k + 1 - j) * lagrangeCoeff n j := by
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℕ) (m : ℕ),
      (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
    intro s f m
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp
  have h_lhs :
      ((Polynomial.X + 1) * (lagrangePoly n).comp (Polynomial.X + 1)).coeff (n - 1 - k) =
        ∑ j ∈ Finset.range n, (n - j).choose (n - 1 - k) * lagrangeCoeff n j := by
    rw [lagrangePoly_eq_sum n hn]
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Finset.mul_sum]
    rw [hcoeff_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hpow :
        (Polynomial.X + 1) *
          (Polynomial.C (lagrangeCoeff n j) * (Polynomial.X + 1) ^ (n - 1 - j)) =
        Polynomial.C (lagrangeCoeff n j) * (Polynomial.X + Polynomial.C (1 : ℕ)) ^ (n - j) := by
      rw [Polynomial.C_1, mul_left_comm, ← pow_succ', show n - 1 - j + 1 = n - j by omega]
    rw [hpow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    simp only [one_pow, one_mul, Nat.cast_id]
    rw [mul_comm]
  rw [h_lhs]
  have hsum_k :
      ∑ j ∈ Finset.range k, (n - j).choose (n - 1 - k) * lagrangeCoeff n j =
        ∑ j ∈ Finset.range k, (n - j).choose (k + 1 - j) * lagrangeCoeff n j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← Nat.choose_symm (by omega), show n - j - (n - 1 - k) = k + 1 - j by omega]
  have hchoose_k : (n - k).choose (n - 1 - k) = n - k := by
    rw [← Nat.choose_symm (by omega), show n - k - (n - 1 - k) = 1 by omega, Nat.choose_one_right]
  by_cases hkn' : k = n - 1
  · have hn_eq : n = k + 1 := by omega
    have hzero : lagrangeCoeff n (k + 1) = 0 := by
      simp only [lagrangeCoeff, ite_eq_right (show ¬ (k + 1 ≤ n - 1) by omega)]
    rw [hzero, zero_add]
    conv_lhs => rw [hn_eq, Finset.sum_range_succ, ← hn_eq]
    rw [hsum_k, hchoose_k, add_comm]
  · have hsub :
        ∑ j ∈ Finset.range n, (n - j).choose (n - 1 - k) * lagrangeCoeff n j =
          ∑ j ∈ Finset.range (k + 2), (n - j).choose (n - 1 - k) * lagrangeCoeff n j := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 => ?_
      simp only [Finset.mem_range] at hj1 hj2
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, hsum_k, hchoose_k,
      show n - (k + 1) = n - 1 - k by omega, Nat.choose_self, one_mul]
    ring

/-- **Lemma (Section 2)**: For `1 ≤ k ≤ n - 1`, the coefficients `A^(k)` satisfy the recurrence
`k * A^(k) = ∑_{j=0}^{k-1} C(n - j, k + 1 - j) * A^(j)`. -/
theorem lemma_2_recurrence (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n - 1) :
    k * lagrangeCoeff n k =
      ∑ j ∈ Finset.range k, (n - j).choose (k + 1 - j) * lagrangeCoeff n j := by
  have h := congrArg (fun p : Polynomial ℕ => p.coeff (n - 1 - k)) (lemma_2_shift_identity n hn)
  rw [coeff_lhs_shift n k hn hk hkn, coeff_rhs_shift n k hn hk hkn] at h
  have hnk : k + (n - k) = n := by omega
  have hmul : n * lagrangeCoeff n k = k * lagrangeCoeff n k + (n - k) * lagrangeCoeff n k := by
    rw [← add_mul, hnk]
  omega

/-! ### Section 3: Corollary — Elementary Symmetric Polynomials and `(n - 1)!` -/

/-- **Corollary (Section 3)**: `A^(k)` is the `k`-th elementary symmetric sum of
`1, 2, ..., n - 1`. -/
theorem corollary_3_esymm (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    lagrangeCoeff n k = ∑ s ∈ (Finset.Ico 1 n).powersetCard k, ∏ i ∈ s, i := by
  simp only [lagrangeCoeff, hk, ↓reduceIte, lagrangePoly]
  rw [Finset.prod_X_add_C_coeff (Finset.Ico 1 n) (fun i => i)]
  · simp only [Nat.card_Ico]
    rw [show n - 1 - (n - 1 - k) = k by omega]
  · simp only [Nat.card_Ico]
    omega

/-- The leading coefficient `A^(0)` equals `1` (Sections 2–3). -/
theorem lagrangeCoeff_zero (n : ℕ) (hn : 1 ≤ n) : lagrangeCoeff n 0 = 1 := by
  rw [corollary_3_esymm n 0 hn (Nat.zero_le _), Finset.powersetCard_zero, Finset.sum_singleton,
    Finset.prod_empty]

/-- **Corollary (Section 3)**: The last coefficient `A^(n-1)` equals `(n - 1)!`. -/
theorem corollary_3_last (n : ℕ) (hn : 1 ≤ n) : lagrangeCoeff n (n - 1) = (n - 1)! := by
  rw [corollary_3_esymm n (n - 1) hn le_rfl]
  have hcard : (Finset.Ico 1 n).card = n - 1 := by simp
  have hps : (Finset.Ico 1 n).powersetCard (n - 1) = {Finset.Ico 1 n} := by
    rw [← hcard, Finset.powersetCard_self]
  rw [hps, Finset.sum_singleton]
  rw [show Finset.Ico 1 n = Finset.Ico 1 ((n - 1) + 1) by congr 1; omega]
  exact Finset.prod_Ico_id_eq_factorial (n - 1)

/-- The recurrence of Section 2 specialized to `k = n - 1` (Section 4):
`(n - 1) * A^(n-1) = 1 + A' + A'' + ... + A^(n-2)`. -/
lemma lagrangeCoeff_last_recurrence (n : ℕ) (hn : 2 ≤ n) :
    (n - 1) * lagrangeCoeff n (n - 1) =
      1 + ∑ j ∈ Finset.Ico 1 (n - 1), lagrangeCoeff n j := by
  rw [lemma_2_recurrence n (n - 1) (by omega) (by omega) le_rfl]
  have h1 : ∑ j ∈ Finset.range (n - 1), (n - j).choose (n - 1 + 1 - j) * lagrangeCoeff n j =
      ∑ j ∈ Finset.range (n - 1), lagrangeCoeff n j := by
    apply Finset.sum_congr rfl
    intro j _
    have hsub : n - 1 + 1 - j = n - j := by omega
    rw [hsub, Nat.choose_self, one_mul]
  rw [h1, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n - 1),
    lagrangeCoeff_zero n (by omega)]

/-! ### Section 4: Theorem — Prime Divisibility of Lagrange's Coefficients -/

/-- **Theorem (Section 4, 1°)**: For prime `n`, every intermediate coefficient `A^(k)`
(`1 ≤ k ≤ n - 2`) is divisible by `n`. -/
theorem theorem_4_part1 (n k : ℕ) (hn : n.Prime) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    n ∣ lagrangeCoeff n k := by
  have hn2 : 2 ≤ n := hn.two_le
  revert hk1 hk2
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hk2
    have hrec : k * lagrangeCoeff n k =
        ∑ j ∈ Finset.range k, (n - j).choose (k + 1 - j) * lagrangeCoeff n j :=
      lemma_2_recurrence n k (by omega) hk1 (by omega)
    have hdiv : n ∣ k * lagrangeCoeff n k := by
      rw [hrec]
      refine Finset.dvd_sum fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Nat.sub_zero]
        exact dvd_mul_of_dvd_left (hn.dvd_choose_self (by omega) (by omega)) _
      · exact dvd_mul_of_dvd_right (ih j hjk (by omega) (by omega)) _
    rcases hn.dvd_mul.mp hdiv with hnk | h
    · exact absurd (Nat.le_of_dvd (by omega) hnk) (by omega)
    · exact h

/-- **Theorem (Section 4, 2°)**: For prime `n`, `A^(n-1) + 1` is divisible by `n`. -/
theorem theorem_4_part2 (n : ℕ) (hn : n.Prime) :
    n ∣ lagrangeCoeff n (n - 1) + 1 := by
  have h2 : 2 ≤ n := hn.two_le
  have hrec := lagrangeCoeff_last_recurrence n h2
  have heq : n * lagrangeCoeff n (n - 1) =
      (lagrangeCoeff n (n - 1) + 1) + ∑ j ∈ Finset.Ico 1 (n - 1), lagrangeCoeff n j := by
    have hsub : (n - 1) * lagrangeCoeff n (n - 1) + lagrangeCoeff n (n - 1) =
        n * lagrangeCoeff n (n - 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hsum : n ∣ ∑ j ∈ Finset.Ico 1 (n - 1), lagrangeCoeff n j := by
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact theorem_4_part1 n j hn hj.1 (by omega)
  have hdvd : n ∣ (lagrangeCoeff n (n - 1) + 1) + ∑ j ∈ Finset.Ico 1 (n - 1), lagrangeCoeff n j :=
    heq ▸ dvd_mul_right n _
  exact (Nat.dvd_add_left hsum).mp hdvd

/-- **Theorem (Section 4)**: Combined divisibility theorem for all coefficients `A', ..., A^(n-1)`
when `n` is prime. -/
theorem theorem_4 (n : ℕ) (hn : n.Prime) :
    (∀ k, 1 ≤ k → k ≤ n - 2 → n ∣ lagrangeCoeff n k) ∧
      n ∣ lagrangeCoeff n (n - 1) + 1 :=
  ⟨fun k hk1 hk2 => theorem_4_part1 n k hn hk1 hk2, theorem_4_part2 n hn⟩

/-! ### Section 5: Corollary I — Wilson's Theorem and Fermat's Little Theorem -/

/-- **Corollary I (Section 5, Wilson's Theorem)**: If `n` is prime, then `n ∣ (n - 1)! + 1`. -/
theorem corollary_1_wilson (n : ℕ) (hn : n.Prime) : n ∣ (n - 1)! + 1 := by
  rw [← corollary_3_last n hn.one_le]
  exact theorem_4_part2 n hn

/-- Evaluation of `∏_{j=1}^{n-1} (x + j)` over `ℤ` in terms of `lagrangeCoeff` (Section 5). -/
lemma lagrangePoly_eval_int (n : ℕ) (hn : 1 ≤ n) (x : ℤ) :
    (∏ j ∈ Finset.Ico 1 n, (x + (j : ℤ))) =
      ∑ k ∈ Finset.range n, (lagrangeCoeff n k : ℤ) * x ^ (n - 1 - k) := by
  have h := congrArg (Polynomial.eval₂RingHom (Nat.castRingHom ℤ) x) (lagrangePoly_eq_sum n hn)
  rw [lagrangePoly, map_prod, map_sum] at h
  simpa using h

/-- **Corollary I (Section 5)**: For prime `n` and any integer `x`,
`n ∣ (x + 1)(x + 2)⋯(x + n - 1) - x^(n - 1) + 1`. -/
theorem corollary_1_general_congruence (n : ℕ) (hn : n.Prime) (x : ℤ) :
    (n : ℤ) ∣ (∏ j ∈ Finset.Ico 1 n, (x + (j : ℤ))) - x ^ (n - 1) + 1 := by
  rw [lagrangePoly_eval_int n hn.one_le x]
  have hn2 : 2 ≤ n := hn.two_le
  have hrange : Finset.range n = insert 0 (insert (n - 1) (Finset.Ico 1 (n - 1))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert, Finset.sum_insert]
  · simp only [lagrangeCoeff_zero n hn.one_le, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.sub_self, pow_zero, mul_one]
    have heq :
        x ^ (n - 1) +
            ((lagrangeCoeff n (n - 1) : ℤ) +
              ∑ k ∈ Finset.Ico 1 (n - 1), (lagrangeCoeff n k : ℤ) * x ^ (n - 1 - k)) -
            x ^ (n - 1) + 1 =
          ((lagrangeCoeff n (n - 1) + 1 : ℕ) : ℤ) +
            ∑ k ∈ Finset.Ico 1 (n - 1), (lagrangeCoeff n k : ℤ) * x ^ (n - 1 - k) := by
      push_cast
      ring
    rw [heq]
    apply dvd_add
    · exact Int.natCast_dvd_natCast.mpr (theorem_4_part2 n hn)
    · apply Finset.dvd_sum
      intro k hk
      rw [Finset.mem_Ico] at hk
      apply dvd_mul_of_dvd_left
      exact Int.natCast_dvd_natCast.mpr (theorem_4_part1 n k hn hk.1 (by omega))
  · simp only [Finset.mem_Ico, lt_self_iff_false, and_false, not_false_eq_true]
  · simp only [Finset.mem_insert, Finset.mem_Ico]
    omega

/-- **Corollary I (Section 5, 1°)**: If `n` is prime and `n ∣ x`, then
`n ∣ (x + 1)(x + 2)⋯(x + n - 1) + 1`. -/
theorem corollary_1_case1 (n : ℕ) (hn : n.Prime) (x : ℤ) (hx : (n : ℤ) ∣ x) :
    (n : ℤ) ∣ (∏ j ∈ Finset.Ico 1 n, (x + (j : ℤ))) + 1 := by
  have h1 := corollary_1_general_congruence n hn x
  have h2 : (n : ℤ) ∣ x ^ (n - 1) := dvd_pow hx (by have := hn.two_le; omega)
  have h3 := dvd_add h1 h2
  rwa [show (∏ j ∈ Finset.Ico 1 n, (x + (j : ℤ))) - x ^ (n - 1) + 1 + x ^ (n - 1) =
    (∏ j ∈ Finset.Ico 1 n, (x + (j : ℤ))) + 1 by ring] at h3

/-- If `n ∤ x`, then some `x + j` with `1 ≤ j ≤ n - 1` is divisible by `n` (Section 5, 2°). -/
lemma exists_dvd_shift_of_not_dvd (n : ℕ) (hn : 1 ≤ n) (x : ℤ) (hx : ¬ (n : ℤ) ∣ x) :
    ∃ j ∈ Finset.Ico 1 n, (n : ℤ) ∣ x + (j : ℤ) := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hr0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x (by omega)
  have hrlt : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x hn0
  have hrne : x % (n : ℤ) ≠ 0 := fun h => hx (Int.dvd_of_emod_eq_zero h)
  refine ⟨((n : ℤ) - x % (n : ℤ)).toNat, ?_, ?_⟩
  · rw [Finset.mem_Ico]
    omega
  · refine ⟨x / (n : ℤ) + 1, ?_⟩
    have hdiv : (n : ℤ) * (x / (n : ℤ)) + x % (n : ℤ) = x := Int.mul_ediv_add_emod x (n : ℤ)
    have htoNat : (((n : ℤ) - x % (n : ℤ)).toNat : ℤ) = (n : ℤ) - x % (n : ℤ) := by omega
    rw [mul_add, mul_one]
    linarith

/-- **Corollary I (Section 5, 2°, Fermat's Little Theorem)**: If `n` is prime and `n ∤ x`,
then `n ∣ x^(n - 1) - 1`. -/
theorem corollary_1_fermat (n : ℕ) (hn : n.Prime) (x : ℤ) (hx : ¬ (n : ℤ) ∣ x) :
    (n : ℤ) ∣ x ^ (n - 1) - 1 := by
  obtain ⟨j, hj_mem, hj_dvd⟩ := exists_dvd_shift_of_not_dvd n hn.one_le x hx
  have hprod : (n : ℤ) ∣ ∏ k ∈ Finset.Ico 1 n, (x + (k : ℤ)) :=
    dvd_trans hj_dvd (Finset.dvd_prod_of_mem (fun k : ℕ => x + (k : ℤ)) hj_mem)
  have hcong := corollary_1_general_congruence n hn x
  have hsub := dvd_sub hprod hcong
  convert hsub using 1
  ring

/-! ### Section 6: Corollary II — Folded Factorials, `4m + 1`, and `4m - 1` -/

/-- Congruence `∏_{j=n-k}^{n-1} j ≡ (-1)^k * k! (mod n)` for `k ≤ n - 1` (Section 6). -/
lemma prod_tail_modEq (n k : ℕ) (hk : k ≤ n - 1) :
    (∏ j ∈ Finset.Ico (n - k) n, (j : ℤ)) ≡ (-1 : ℤ) ^ k * (k ! : ℤ) [ZMOD (n : ℤ)] := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hIco : Finset.Ico (n - (k + 1)) n = insert (n - (k + 1)) (Finset.Ico (n - k) n) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]
    have h1 : ((n - (k + 1) : ℕ) : ℤ) ≡ -((k + 1 : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      rw [Nat.cast_sub (by omega : k + 1 ≤ n)]
      push_cast
      ring
    have h2 :
        -((k + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ k * (k ! : ℤ)) =
          (-1 : ℤ) ^ (k + 1) * ((k + 1)! : ℤ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [← h2]
    exact h1.mul (ih (by omega))

/-- **Corollary II (Section 6)**: For prime `n` and `0 ≤ k ≤ n - 1`,
`n ∣ k! * (n - 1 - k)! + (-1)^k`. -/
theorem corollary_2_folded (n k : ℕ) (hn : n.Prime) (hk : k ≤ n - 1) :
    (n : ℤ) ∣ ((k ! * (n - 1 - k)! : ℕ) : ℤ) + (-1 : ℤ) ^ k := by
  have hn1 : 1 ≤ n := hn.one_le
  have h1 : ∏ j ∈ Finset.Ico 1 n, j = (n - 1)! := by
    rw [← Finset.prod_Ico_id_eq_factorial, Nat.sub_add_cancel hn1]
  have h2 : ∏ j ∈ Finset.Ico 1 (n - k), j = (n - 1 - k)! := by
    have h : n - k = (n - 1 - k) + 1 := by omega
    rw [h, Finset.prod_Ico_id_eq_factorial]
  have hsplit :
      ((n - 1 - k)! : ℤ) * (∏ j ∈ Finset.Ico (n - k) n, (j : ℤ)) = ((n - 1)! : ℤ) := by
    rw [← h1, ← h2]
    push_cast
    exact Finset.prod_Ico_consecutive (fun j : ℕ => (j : ℤ)) (by omega) (by omega)
  have hwilson : (n : ℤ) ∣ ((n - 1)! : ℤ) + 1 := by
    exact_mod_cast corollary_1_wilson n hn
  have hwilson_mod : (-1 : ℤ) ≡ ((n - 1)! : ℤ) [ZMOD (n : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa [sub_neg_eq_add] using hwilson
  have hstep1 :
      ((n - 1)! : ℤ) ≡ ((n - 1 - k)! : ℤ) * ((-1 : ℤ) ^ k * (k ! : ℤ)) [ZMOD (n : ℤ)] := by
    rw [← hsplit]
    exact (prod_tail_modEq n k hk).mul_left _
  have hstep2 :
      (-1 : ℤ) ≡ ((n - 1 - k)! : ℤ) * ((-1 : ℤ) ^ k * (k ! : ℤ)) [ZMOD (n : ℤ)] :=
    hwilson_mod.trans hstep1
  have hstep3 := hstep2.mul_left ((-1 : ℤ) ^ k)
  rw [Int.modEq_iff_dvd] at hstep3
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have heq :
      (-1 : ℤ) ^ k * (((n - 1 - k)! : ℤ) * ((-1 : ℤ) ^ k * (k ! : ℤ))) - (-1 : ℤ) ^ k * (-1 : ℤ) =
        ((k ! * (n - 1 - k)! : ℕ) : ℤ) + (-1 : ℤ) ^ k := by
    push_cast
    calc
      (-1 : ℤ) ^ k * (((n - 1 - k)! : ℤ) * ((-1 : ℤ) ^ k * (k ! : ℤ))) - (-1 : ℤ) ^ k * (-1 : ℤ)
          = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) * ((k ! : ℤ) * ((n - 1 - k)! : ℤ)) + (-1 : ℤ) ^ k := by
            ring
      _ = (k ! : ℤ) * ((n - 1 - k)! : ℤ) + (-1 : ℤ) ^ k := by
            rw [hsq, one_mul]
  rwa [heq] at hstep3

/-- **Corollary II (Section 6)**: For an odd prime `n`,
`n ∣ (((n - 1) / 2)!)^2 + (-1)^((n - 1) / 2)`. -/
theorem corollary_2_half_sq (n : ℕ) (hn : n.Prime) (hodd : Odd n) :
    (n : ℤ) ∣ ((((n - 1) / 2)! ^ 2 : ℕ) : ℤ) + (-1 : ℤ) ^ ((n - 1) / 2) := by
  have h := corollary_2_folded n ((n - 1) / 2) hn (by omega)
  have heq : n - 1 - (n - 1) / 2 = (n - 1) / 2 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  rw [heq, ← sq] at h
  exact h

/-- **Corollary II (Section 6, 1°)**: If `4m + 1` is prime, then `(4m + 1) ∣ ((2m)!)^2 + 1`,
exhibiting an explicit sum of two squares divisible by `4m + 1`. -/
theorem corollary_2_four_mul_add_one (m : ℕ) (hp : (4 * m + 1).Prime) :
    (4 * m + 1) ∣ ((2 * m)!) ^ 2 + 1 := by
  have hodd : Odd (4 * m + 1) := ⟨2 * m, by ring⟩
  have h := corollary_2_half_sq (4 * m + 1) hp hodd
  have hdiv : (4 * m + 1 - 1) / 2 = 2 * m := by omega
  have hpow : (-1 : ℤ) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hdiv, hpow] at h
  rw [← Int.natCast_dvd_natCast]
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- **Corollary II (Section 6, 2°)**: If `4m - 1` is prime (`m ≥ 1`), then
`4m - 1` divides either `(2m - 1)! + 1` or `(2m - 1)! - 1`. -/
theorem corollary_2_four_mul_sub_one (m : ℕ) (hm : 1 ≤ m) (hp : (4 * m - 1).Prime) :
    (4 * m - 1) ∣ (2 * m - 1)! + 1 ∨ (4 * m - 1) ∣ (2 * m - 1)! - 1 := by
  have hodd : Odd (4 * m - 1) := ⟨2 * m - 1, by omega⟩
  have h := corollary_2_half_sq (4 * m - 1) hp hodd
  have hhalf : (4 * m - 1 - 1) / 2 = 2 * m - 1 := by omega
  rw [hhalf] at h
  have hpow : (-1 : ℤ) ^ (2 * m - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
  rw [hpow] at h
  have hpos : 1 ≤ (2 * m - 1)! := Nat.factorial_pos (2 * m - 1)
  have hfac :
      (((2 * m - 1)! ^ 2 : ℕ) : ℤ) + -1 =
        ((((2 * m - 1)! + 1) * ((2 * m - 1)! - 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hpos]
    ring
  rw [hfac, Int.ofNat_dvd] at h
  exact hp.dvd_mul.mp h

/-! ### Section 7: Remark I — Converse of Wilson's Theorem and Primality Tests -/

/-- **Remark I (Section 7)**: Converse of Wilson's Theorem: if `n ≥ 2` and `n ∣ (n - 1)! + 1`,
then `n` is prime. -/
theorem remark_1_wilson_converse (n : ℕ) (hn : 2 ≤ n) (hdvd : n ∣ (n - 1)! + 1) :
    n.Prime := by
  by_contra hnp
  set d := n.minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ n := Nat.minFac_dvd n
  have hd_le : d ≤ n := Nat.minFac_le (by omega)
  have hd_ne : d ≠ n := fun h => hnp (h ▸ hd_prime)
  have hd_fac : d ∣ (n - 1)! := Nat.dvd_factorial hd_prime.pos (by omega)
  have hd_add : d ∣ (n - 1)! + 1 := dvd_trans hd_dvd hdvd
  have hd_one : d ∣ 1 := (Nat.dvd_add_right hd_fac).mp hd_add
  exact hd_prime.ne_one (Nat.dvd_one.mp hd_one)

/-- **Remark I (Section 7)**: Wilson's primality characterization for `n ≥ 2`:
`n` is prime iff `n ∣ (n - 1)! + 1`. -/
theorem remark_1_wilson_iff (n : ℕ) (hn : 2 ≤ n) :
    n.Prime ↔ n ∣ (n - 1)! + 1 :=
  ⟨corollary_1_wilson n, remark_1_wilson_converse n hn⟩

/-- **Remark I (Section 7)**: Direct primality criterion for odd `n ≥ 3`:
`n` is prime iff `(n - 2)! % n = 1`. -/
theorem remark_1_odd_criterion (n : ℕ) (hn : 3 ≤ n) (_hodd : Odd n) :
    n.Prime ↔ (n - 2)! % n = 1 := by
  constructor
  · intro hp
    have h := corollary_2_folded n 1 hp (by omega)
    have hpos : 1 ≤ (n - 2)! := Nat.factorial_pos _
    have h1 : n ∣ (n - 2)! - 1 := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub hpos, Nat.cast_one, sub_eq_add_neg]
      simpa [Nat.factorial_one, show n - 1 - 1 = n - 2 by omega] using h
    obtain ⟨q, hq⟩ := h1
    have hq' : (n - 2)! = n * q + 1 := by omega
    rw [hq', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · intro hmod
    apply remark_1_wilson_converse n (by omega)
    set q := (n - 2)! / n
    have hdiv : n * q + 1 = (n - 2)! := by
      simpa [q, hmod] using Nat.div_add_mod (n - 2)! n
    have hfac : (n - 1)! = (n - 1) * (n - 2)! := by
      have hsub : n - 1 = (n - 2) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    refine ⟨(n - 1) * q + 1, ?_⟩
    rw [hfac, ← hdiv]
    zify [show 1 ≤ n by omega]
    ring

/-- **Remark I (Section 7)**: Simplified primality criterion for `n = 4m + 1` (`m ≥ 1`):
`4m + 1` is prime iff `(4m + 1) ∣ ((2m)!)^2 + 1`. -/
theorem remark_1_four_mul_add_one_iff (m : ℕ) (hm : 1 ≤ m) :
    (4 * m + 1).Prime ↔ (4 * m + 1) ∣ ((2 * m)!) ^ 2 + 1 := by
  refine ⟨corollary_2_four_mul_add_one m, fun hdvd => ?_⟩
  by_contra hnp
  have hp : (4 * m + 1).minFac.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : (4 * m + 1).minFac ∣ 4 * m + 1 := Nat.minFac_dvd (4 * m + 1)
  have hp_sq : (4 * m + 1).minFac ^ 2 ≤ 4 * m + 1 :=
    Nat.minFac_sq_le_self (by omega) hnp
  have hp_le : (4 * m + 1).minFac ≤ 2 * m := by nlinarith
  have hp_fac : (4 * m + 1).minFac ∣ (2 * m)! :=
    Nat.dvd_factorial hp.pos hp_le
  have hp_fac_sq : (4 * m + 1).minFac ∣ ((2 * m)!) ^ 2 :=
    dvd_pow hp_fac (by decide)
  have hp_one : (4 * m + 1).minFac ∣ 1 :=
    (Nat.dvd_add_right hp_fac_sq).mp (dvd_trans hp_dvd hdvd)
  exact hp.not_dvd_one hp_one

/-- **Remark I (Section 7)**: Simplified primality criterion for `n = 4m - 1` (`m ≥ 1`):
`4m - 1` is prime iff `(4m - 1) ∣ (2m - 1)! + 1` or `(4m - 1) ∣ (2m - 1)! - 1`. -/
theorem remark_1_four_mul_sub_one_iff (m : ℕ) (hm : 1 ≤ m) :
    (4 * m - 1).Prime ↔ (4 * m - 1) ∣ (2 * m - 1)! + 1 ∨ (4 * m - 1) ∣ (2 * m - 1)! - 1 := by
  refine ⟨corollary_2_four_mul_sub_one m hm, fun hdvd => ?_⟩
  by_cases hm1 : m = 1
  · subst hm1; decide
  have hm2 : 2 ≤ m := by omega
  by_contra hnp
  set n := 4 * m - 1
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hp_le : p ≤ 2 * m - 1 := by
    have h1 : 2 * m - 1 + 1 = 2 * m := by omega
    have h2 : n + 1 = 4 * m := by omega
    nlinarith
  have hp_fac : p ∣ (2 * m - 1)! := Nat.dvd_factorial hp.pos hp_le
  have hp_n : p ∣ n := Nat.minFac_dvd n
  rcases hdvd with h | h
  · have hp1 : p ∣ 1 := (Nat.dvd_add_right hp_fac).mp (dvd_trans hp_n h)
    exact hp.not_dvd_one hp1
  · have hp_sub : p ∣ (2 * m - 1)! - 1 := dvd_trans hp_n h
    have hp1 : p ∣ 1 :=
      (Nat.dvd_add_right hp_sub).mp (by rwa [Nat.sub_add_cancel (Nat.factorial_pos _)])
    exact hp.not_dvd_one hp1

/-! ### Section 8: Remark II — Finite Differences and Second Proof of Wilson from Fermat -/

/-- Forward finite difference operator `(Δ f)(x) = f(x + 1) - f(x)` on `ℤ → ℤ` (Section 8). -/
@[expose] def fwdDiff (f : ℤ → ℤ) (x : ℤ) : ℤ := f (x + 1) - f x

/-- Explicit binomial formula for the `k`-th forward difference `(Δ^k f)(x)` (Section 8). -/
lemma fwdDiff_iter_eq_sum (k : ℕ) (f : ℤ → ℤ) (x : ℤ) :
    (fwdDiff^[k] f) x =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ j * (k.choose j : ℤ) * f (x + ((k - j : ℕ) : ℤ)) := by
  induction k generalizing x with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (x + 1), ih x]
    rw [Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ j * ((k + 1).choose j : ℤ) * f (x + ((k
        + 1 - j : ℕ) : ℤ))) (k + 1)]
    have hsplit :
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℤ) * f (x + ((k + 1 - (j + 1) : ℕ) : ℤ)) =
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (j + 1) * (k.choose (j + 1) : ℤ) * f (x + ((k - j : ℕ) : ℤ))) -
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ j * (k.choose j : ℤ) * f (x + ((k - j : ℕ) : ℤ)) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub]
      push_cast
      ring
    rw [hsplit]
    have hfirst :
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ j * (k.choose j : ℤ) * f (x + 1 + ((k - j : ℕ) : ℤ)) =
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (j + 1) * (k.choose (j + 1) : ℤ) * f (x + ((k - j : ℕ) : ℤ))) +
        (-1 : ℤ) ^ 0 * ((k + 1).choose 0 : ℤ) * f (x + ((k + 1 - 0 : ℕ) : ℤ)) := by
      rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k]
      simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero,
        Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hsub : x + 1 + ((k - (j + 1) : ℕ) : ℤ) = x + ((k - j : ℕ) : ℤ) := by
          omega
        rw [hsub]
      · congr 1
        omega
    linarith

/-- Linearity of `Δ^k` with respect to scalar multiplication (Section 8). -/
lemma fwdDiff_iter_const_mul (k : ℕ) (c : ℤ) (f : ℤ → ℤ) (x : ℤ) :
    (fwdDiff^[k] (fun y => c * f y)) x = c * (fwdDiff^[k] f) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, mul_sub]

/-- Linearity of `Δ^k` with respect to finite sums (Section 8). -/
lemma fwdDiff_iter_sum {ι : Type*} (s : Finset ι) (k : ℕ) (g : ι → ℤ → ℤ) (x : ℤ) :
    (fwdDiff^[k] (fun y => ∑ i ∈ s, g i y)) x = ∑ i ∈ s, (fwdDiff^[k] (g i)) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, Finset.sum_sub_distrib]

/-- The `k`-th forward difference of `y ↦ y^r` vanishes for `r < k` (Section 8). -/
lemma fwdDiff_pow_lt (k r : ℕ) (hr : r < k) (x : ℤ) :
    (fwdDiff^[k] (fun y : ℤ => y ^ r)) x = 0 := by
  induction k generalizing r x with
  | zero => omega
  | succ k ih =>
    have hdiff : fwdDiff (fun y : ℤ => y ^ r) =
        fun y : ℤ => ∑ i ∈ Finset.range r, (r.choose i : ℤ) * y ^ i := by
      funext y
      simp only [fwdDiff, add_pow, Finset.sum_range_succ, one_pow, mul_one, Nat.choose_self,
        Nat.cast_one, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [Function.iterate_succ_apply, hdiff, fwdDiff_iter_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [fwdDiff_iter_const_mul, ih i (by rw [Finset.mem_range] at hi; omega) x, mul_zero]

/-- The `k`-th forward difference of `y ↦ y^k` is constantly `k!` (Section 8). -/
lemma fwdDiff_pow_self (k : ℕ) (x : ℤ) :
    (fwdDiff^[k] (fun y : ℤ => y ^ k)) x = (k ! : ℤ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep :
        fwdDiff (fun y : ℤ => y ^ (k + 1)) =
          fun y : ℤ => ∑ i ∈ Finset.range (k + 1), ((k + 1).choose i : ℤ) * y ^ i := by
      funext y
      simp only [fwdDiff]
      rw [add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun i _ => mul_comm (y ^ i) _
    rw [hstep, fwdDiff_iter_sum, Finset.sum_range_succ]
    have hzero :
        ∑ i ∈ Finset.range k,
          fwdDiff^[k] (fun y : ℤ => ((k + 1).choose i : ℤ) * y ^ i) x = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [fwdDiff_iter_const_mul, fwdDiff_pow_lt k i (Finset.mem_range.mp hi) x, mul_zero]
    rw [hzero, zero_add, fwdDiff_iter_const_mul, ih x, Nat.choose_succ_self_right,
      Nat.factorial_succ]
    push_cast
    ring

/-- **Remark II (Section 8)**: Finite-difference identity for `m!`:
`m! = ∑_{j=0}^{m} (-1)^j * C(m, j) * (m + 1 - j)^m`. -/
theorem remark_2_factorial_difference_identity (m : ℕ) :
    (m ! : ℤ) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ j * (m.choose j : ℤ) * ((m + 1 - j : ℕ) : ℤ) ^ m := by
  rw [← fwdDiff_pow_self m 1, fwdDiff_iter_eq_sum m (fun y : ℤ => y ^ m) 1]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  congr 2
  omega

/-- Alternating sum of binomial coefficients without the `j = 0` term equals `-1` (Section 8). -/
lemma alt_sum_choose_tail (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Ico 1 (m + 1), (-1 : ℤ) ^ j * (m.choose j : ℤ) = -1 := by
  have h := add_pow (-1 : ℤ) 1 m
  rw [neg_add_cancel, zero_pow (by omega : m ≠ 0)] at h
  simp only [one_pow, mul_one] at h
  have hsplit : Finset.Ico 0 (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
    ext x
    simp
    omega
  rw [Finset.range_eq_Ico, hsplit, Finset.sum_insert (by simp)] at h
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  linarith

/-- **Remark II (Section 8)**: Lagrange's second proof of Wilson's Theorem directly from
Fermat's Little Theorem via `(n - 1)`-th finite differences. -/
theorem remark_2_wilson_from_fermat (n : ℕ) (hn : 2 ≤ n)
    (hFermat : ∀ a : ℤ, ¬ ((n : ℤ) ∣ a) → (n : ℤ) ∣ a ^ (n - 1) - 1) :
    n ∣ (n - 1)! + 1 := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  have hn1 : n - 1 + 1 = n := by omega
  have h1 := remark_2_factorial_difference_identity (n - 1)
  have h2 := alt_sum_choose_tail (n - 1) (by omega)
  rw [hn1] at h1 h2
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)] at h1
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, zero_add] at h1
  have heq : ((n - 1)! : ℤ) + 1 =
      (n : ℤ) ^ (n - 1) +
        ∑ j ∈ Finset.Ico 1 n,
          (-1 : ℤ) ^ j * ((n - 1).choose j : ℤ) * (((n - j : ℕ) : ℤ) ^ (n - 1) - 1) := by
    have hsum :
        ∑ j ∈ Finset.Ico 1 n,
          (-1 : ℤ) ^ j * ((n - 1).choose j : ℤ) * (((n - j : ℕ) : ℤ) ^ (n - 1) - 1) =
        (∑ j ∈ Finset.Ico 1 n,
          (-1 : ℤ) ^ j * ((n - 1).choose j : ℤ) * ((n - j : ℕ) : ℤ) ^ (n - 1)) -
        ∑ j ∈ Finset.Ico 1 n, (-1 : ℤ) ^ j * ((n - 1).choose j : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  rw [heq]
  refine dvd_add (dvd_pow_self _ (by omega)) (Finset.dvd_sum fun j hj => ?_)
  rw [Finset.mem_Ico] at hj
  refine dvd_mul_of_dvd_right (hFermat ((n - j : ℕ) : ℤ) ?_) _
  intro hdvd
  rw [Int.natCast_dvd_natCast] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Remark II (Section 8)**: Wilson's Theorem via finite differences and Fermat's Little
Theorem. -/
theorem remark_2_wilson_second_proof (n : ℕ) (hn : n.Prime) : n ∣ (n - 1)! + 1 :=
  remark_2_wilson_from_fermat n hn.two_le (fun x hx => corollary_1_fermat n hn x hx)

/-! ### Section 9: Remark III — Waring's Theorems on Primes in Arithmetic Progression -/

/-- Primorial `k# = ∏_{q ≤ k, q prime} q` (Section 9). -/
@[expose] def primorial (k : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range (k + 1)).filter Nat.Prime, q

/-- Every prime is `2`, `3`, or congruent to `±1 (mod 6)` (Section 9, 1°). -/
theorem prime_mod_six (p : ℕ) (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ p % 6 = 1 ∨ p % 6 = 5 := by
  by_cases h2 : p = 2
  · exact Or.inl h2
  · by_cases h3 : p = 3
    · exact Or.inr (Or.inl h3)
    · have hnd2 : p % 2 ≠ 0 := fun h =>
        h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      have hnd3 : p % 3 ≠ 0 := fun h =>
        h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
      omega

/-- If `p, p + a, ..., p + (k - 1)a` are all prime with `a > 0`, then `k ≤ p` (Section 9). -/
lemma ap_primes_first_ge (p a k : ℕ) (ha : 0 < a)
    (hprimes : ∀ i < k, (p + i * a).Prime) : k ≤ p := by
  by_contra h
  push Not at h
  have hp : p.Prime := by
    simpa using hprimes 0 (by omega)
  have hpk : (p + p * a).Prime := hprimes p h
  have hdvd : p ∣ p + p * a := ⟨1 + a, by ring⟩
  rcases hpk.eq_one_or_self_of_dvd p hdvd with h1 | h2
  · have := hp.two_le
    omega
  · have hpos : 0 < p * a := Nat.mul_pos hp.pos ha
    omega

/-- If `p + i * a` is prime for all `i < k` and `q ≤ k` is a prime not appearing among these
terms, then `q ∣ a` (Section 9). -/
lemma ap_primes_prime_dvd_diff (p a k q : ℕ) (hq : q.Prime) (hqk : q ≤ k)
    (hprimes : ∀ i < k, (p + i * a).Prime) (hnot : ∀ i < k, p + i * a ≠ q) :
    q ∣ a := by
  by_contra hqa
  have hcop : Nat.Coprime a q := (hq.coprime_iff_not_dvd.mpr hqa).symm
  have : NeZero q := ⟨hq.ne_zero⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime a hcop
  let x : ZMod q := -(p : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)
  let i : ℕ := x.val
  have hiq : i < q := ZMod.val_lt x
  have hik : i < k := lt_of_lt_of_le hiq hqk
  have hzero : ((p + i * a : ℕ) : ZMod q) = 0 := by
    push_cast
    have hix : (i : ZMod q) = x := ZMod.natCast_zmod_val x
    have hua : ((u : (ZMod q)ˣ) : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a hcop
    rw [hix, ← hua]
    dsimp [x]
    rw [mul_assoc, Units.inv_mul, mul_one, add_neg_cancel]
  have hdvd : q ∣ p + i * a := (ZMod.natCast_eq_zero_iff (p + i * a) q).mp hzero
  have heq : q = p + i * a := (Nat.prime_dvd_prime_iff_eq hq (hprimes i hik)).mp hdvd
  exact hnot i hik heq.symm

/-- An arithmetic progression of primes starting at `p` with positive step `a` cannot contain
a `(p + 1)`-th prime term `p + p * a` (Section 9). -/
lemma ap_primes_extend_composite (p a : ℕ) (hp : 2 ≤ p) (ha : 0 < a) :
    ¬ (p + p * a).Prime := by
  have h : p + p * a = p * (1 + a) := by ring
  rw [h]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- **Remark III (Section 9, "et ainsi de suite")**: General primorial divisibility for `k`
primes in arithmetic progression: `primorial k ∣ a` whenever `p ≠ k` (or `a = 0`). -/
theorem remark_3_general (p a k : ℕ)
    (hprimes : ∀ i < k, (p + i * a).Prime) (hnot : p ≠ k ∨ a = 0) :
    primorial k ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact dvd_zero _
  · have hpk : p ≠ k := hnot.resolve_right ha
    have hkp : k < p := by
      have := ap_primes_first_ge p a k (Nat.pos_of_ne_zero ha) hprimes
      omega
    unfold primorial
    have hprod : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q ∣ a) → ∏ q ∈ s, q ∣ a := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert q s hqs ih =>
        intro h
        rw [Finset.prod_insert hqs]
        have hq := h q (Finset.mem_insert_self q s)
        have hs : ∀ r ∈ s, r.Prime ∧ r ∣ a := fun r hr => h r (Finset.mem_insert_of_mem hr)
        have hcop : Nat.Coprime q (∏ r ∈ s, r) :=
          Nat.Coprime.prod_right fun r hr =>
            (Nat.coprime_primes hq.1 (hs r hr).1).2 (fun heq => hqs (heq ▸ hr))
        exact hcop.mul_dvd_of_dvd_of_dvd hq.2 (ih hs)
    apply hprod
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    refine ⟨hq.2, ap_primes_prime_dvd_diff p a k q hq.2 (by omega) hprimes ?_⟩
    intro i _
    omega

/-- **Remark III (Section 9, general max length)**: If `k + 1` primes are in arithmetic
progression with positive step `a`, then `primorial k ∣ a`. -/
theorem remark_3_general_succ (p a k : ℕ) (ha : 0 < a)
    (hprimes : ∀ i < k + 1, (p + i * a).Prime) :
    primorial k ∣ a := by
  have hge := ap_primes_first_ge p a (k + 1) ha hprimes
  exact remark_3_general p a k (fun i hi => hprimes i (by omega)) (Or.inl (by omega))

/-- **Remark III (Section 9, 1°)**: If three primes are in arithmetic progression and none
of them equals `3`, then their common difference is divisible by `6`. -/
theorem remark_3_part1 (p a : ℕ) (hp0 : p.Prime) (hp1 : (p + a).Prime)
    (hp2 : (p + 2 * a).Prime) (hne : p ≠ 3 ∧ p + a ≠ 3 ∧ p + 2 * a ≠ 3) :
    6 ∣ a := by
  have hprim : primorial 3 = 6 := by decide
  rw [← hprim]
  apply remark_3_general p a 3 _ (Or.inl hne.1)
  intro i hi
  interval_cases i
  · simpa using hp0
  · simpa using hp1
  · exact hp2

/-- **Remark III (Section 9, 1°)**: An arithmetic progression of primes starting at `3` with
positive step `a` cannot extend to a fourth prime term; equivalently, any four primes in AP
with positive step have difference divisible by `6`. -/
theorem remark_3_part1_four_terms (p a : ℕ) (ha : 0 < a)
    (hprimes : ∀ i < 4, (p + i * a).Prime) :
    6 ∣ a := by
  have h := remark_3_general_succ p a 3 ha hprimes
  have h3 : primorial 3 = 6 := by decide
  rwa [h3] at h

/-- **Remark III (Section 9, 2°)**: If five primes are in arithmetic progression and none
of them equals `5`, then their common difference is divisible by `30`. -/
theorem remark_3_part2 (p a : ℕ)
    (hprimes : ∀ i < 5, (p + i * a).Prime) (hne : ∀ i < 5, p + i * a ≠ 5) :
    30 ∣ a := by
  have h1 : primorial 5 ∣ a :=
    remark_3_general p a 5 hprimes (Or.inl (by simpa using hne 0 (by omega)))
  have h2 : primorial 5 = 30 := by decide
  rwa [h2] at h1

/-- **Remark III (Section 9, 2°)**: If `5` appears in a 5-term arithmetic progression of
primes with positive step `a`, then `5` must be the first term and the 6th term is composite. -/
theorem remark_3_part2_five_is_first (p a : ℕ) (ha : 0 < a)
    (hprimes : ∀ i < 5, (p + i * a).Prime) (h5 : ∃ i < 5, p + i * a = 5) :
    p = 5 ∧ ¬ (p + 5 * a).Prime := by
  have hge : 5 ≤ p := ap_primes_first_ge p a 5 ha hprimes
  obtain ⟨i, _, hi⟩ := h5
  have hp : p = 5 := by omega
  refine ⟨hp, ?_⟩
  rw [hp]
  exact ap_primes_extend_composite 5 a (by omega) ha

/-- **Remark III (Section 9, 2°)**: Any six primes in arithmetic progression with positive
step have common difference divisible by `30`. -/
theorem remark_3_part2_six_terms (p a : ℕ) (ha : 0 < a)
    (hprimes : ∀ i < 6, (p + i * a).Prime) :
    30 ∣ a := by
  have h := remark_3_general_succ p a 5 ha hprimes
  have h30 : primorial 5 = 30 := by decide
  rwa [h30] at h

/-- **Remark III (Section 9, 3°)**: If seven primes are in arithmetic progression and none
of them equals `7`, then their common difference is divisible by `2 * 3 * 5 * 7 = 210`. -/
theorem remark_3_part3 (p a : ℕ)
    (hprimes : ∀ i < 7, (p + i * a).Prime) (hne : ∀ i < 7, p + i * a ≠ 7) :
    210 ∣ a := by
  have h1 : primorial 7 ∣ a :=
    remark_3_general p a 7 hprimes (Or.inl (by simpa using hne 0 (by omega)))
  have h2 : primorial 7 = 210 := by decide
  rwa [h2] at h1

/-- **Remark III (Section 9, 3°)**: If `7` appears in a 7-term arithmetic progression of
primes with positive step `a`, then `7` must be the first term and the 8th term is composite. -/
theorem remark_3_part3_seven_is_first (p a : ℕ) (ha : 0 < a)
    (hprimes : ∀ i < 7, (p + i * a).Prime) (h7 : ∃ i < 7, p + i * a = 7) :
    p = 7 ∧ ¬ (p + 7 * a).Prime := by
  have hge : 7 ≤ p := ap_primes_first_ge p a 7 ha hprimes
  obtain ⟨i, _, hi⟩ := h7
  have hp : p = 7 := by omega
  refine ⟨hp, ?_⟩
  rw [hp]
  exact ap_primes_extend_composite 7 a (by omega) ha

/-- **Remark III (Section 9, 3°)**: Any eight primes in arithmetic progression with positive
step have common difference divisible by `210`. -/
theorem remark_3_part3_eight_terms (p a : ℕ) (ha : 0 < a)
    (hprimes : ∀ i < 8, (p + i * a).Prime) :
    210 ∣ a := by
  have h := remark_3_general_succ p a 7 ha hprimes
  have h210 : primorial 7 = 210 := by decide
  rwa [h210] at h

/-! ### Non-Vacuity: Concrete Numerical Examples from Sections 1 and 9 -/

/-- Concrete Wilson divisibility examples listed by Lagrange in Section 1
(`n = 3, 5, 7, 11, 13`). -/
theorem section_1_examples :
    3 ∣ 2! + 1 ∧ 5 ∣ 4! + 1 ∧ 7 ∣ 6! + 1 ∧ 11 ∣ 10! + 1 ∧ 13 ∣ 12! + 1 := by
  decide

/-- Concrete prime arithmetic progression examples from Section 9 (`3, 5, 7`, `3, 7, 11`,
`5, 11, 17, 23, 29`, `5, 17, 29, 41, 53`, and `7, 37, 67, 97, 127` with step `30`). -/
theorem section_9_examples :
    (∀ i < 3, (3 + i * 2).Prime) ∧
    (∀ i < 3, (3 + i * 4).Prime) ∧
    (∀ i < 5, (5 + i * 6).Prime) ∧ ¬ (5 + 5 * 6).Prime ∧
    (∀ i < 5, (5 + i * 12).Prime) ∧ ¬ (5 + 5 * 12).Prime ∧
    (∀ i < 5, (7 + i * 30).Prime) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Papers.lagrange_wilson_theorem_1771
