import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push

/-!
# JSP-000516 / Erdős Problem #635: Sets with No Large Divisor Difference

This file provides a complete, self-contained Lean 4 formalization of the asymptotic resolution of
**JSP-000516** ([Erdős Problem #635](https://www.erdosproblems.com/635)):

> Let `t ≥ 1` and `A ⊆ {1, ..., N}` be such that whenever `a, b ∈ A` with `b - a ≥ t` we have
> `¬ (b - a ∣ b)`. Is it true that `|A| ≤ (1/2 + o_t(1)) N`?

We formalize and prove:
1. `JSP516.erdos_635_asymptotic`: For every `t ≥ 1` and `ε > 0`, there exists `N₀` such that every
   `t`-admissible `A ⊆ {1, ..., N}` with `N ≥ N₀` satisfies `(A.card : ℝ) ≤ (1/2 + ε) * N`.
2. `JSP516.erdos_635_limit`: For every `t ≥ 1`, `maxAdmissibleCard N t / N → 1/2` as `N → ∞`.
3. `JSP516.erdos_635_quantitative`: Theorem C.4.1 of Zheng–Zhang–Avigad–Tetali–Welleck
   (arXiv:2608.16977, August 2026): for every `t ≥ 1`, eventually
   `⌈N / 2⌉ ≤ maxAdmissibleCard N t ≤ N / 2 + 3 * N / √(log (log N))`.
4. `JSP516.erdos_635_t_eq_one`: Exact formula `maxAdmissibleCard N 1 = (N + 1) / 2`.
5. `JSP516.erdos_635_lower_bound_t_ge_two`: Erdős's lower bound
   `(N + 1) / 2 + (Nat.log 2 N + 1) / 2 ≤ maxAdmissibleCard N t` for `t ≥ 2`, `N ≥ 1`.

## Attribution
- Mathematical problem: P. Erdős (~1980, letter to I. Ruzsa); R. K. Guy, *A miscellany of Erdős
  problems*, Amer. Math. Monthly 90(2) (1983), 118–120; I. Z. Ruzsa, *Erdős and the integers*,
  J. Number Theory 79 (1999), 115–163.
- Mathematical solution of the asymptotic question: first answered affirmatively in January 2026 by
  Liam Price with ChatGPT-5.2; explicit quantitative proof published by Z. Zheng, S. Zhang,
  J. Avigad, P. Tetali, and S. Welleck, *The Problem Is the Problem: Towards Scalable Mathematical
  Discovery*, arXiv:2608.16977 (August 2026), Appendix C.4, Theorem C.4.1.
- Lean 4 formalization: Qin Zhao (`Drag0ndddd1118`), written from scratch in Lean 4 + Mathlib.
-/

open Finset Filter
open scoped BigOperators Topology

namespace JSP516

/-! ## Section 1: Core Definitions -/

/-- A finite set `A ⊆ ℕ` is `t`-admissible if whenever `a, b ∈ A` satisfy `a < b` and `t ≤ b - a`,
the difference `b - a` does not divide `b`. -/
def IsAdmissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a < b → t ≤ b - a → ¬ (b - a ∣ b)

instance instDecidableIsAdmissible (t : ℕ) (A : Finset ℕ) : Decidable (IsAdmissible t A) := by
  unfold IsAdmissible
  infer_instance

/-- For `t ≥ 1`, `t ≤ b - a` in `ℕ` already implies `a < b`, so `IsAdmissible t A` is equivalent
to the phrasing without the explicit `a < b` hypothesis. -/
lemma isAdmissible_iff_sub_ge {t : ℕ} (ht : 1 ≤ t) (A : Finset ℕ) :
    IsAdmissible t A ↔ ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a ∣ b) := by
  constructor
  · intro h a ha b hb hsub
    exact h a ha b hb (by omega) hsub
  · intro h a ha b hb _ hsub
    exact h a ha b hb hsub

/-- Monotonicity of admissibility in the threshold `t`. -/
lemma isAdmissible_mono {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {A : Finset ℕ} (h : IsAdmissible t₁ A) :
    IsAdmissible t₂ A :=
  fun a ha b hb hlt hsub => h a ha b hb hlt (le_trans hle hsub)

/-- For `a < b`, `b - a` divides `b` if and only if `b - a` divides `a`. -/
lemma sub_dvd_right_iff_left {a b : ℕ} (hab : a < b) : (b - a ∣ b) ↔ (b - a ∣ a) := by
  have hba : a + (b - a) = b := Nat.add_sub_of_le (le_of_lt hab)
  constructor
  · intro h
    have h1 : b - a ∣ a + (b - a) := hba.symm ▸ h
    exact (Nat.dvd_add_left (dvd_refl (b - a))).mp h1
  · intro h
    have h1 : b - a ∣ a + (b - a) := dvd_add h (dvd_refl (b - a))
    rwa [hba] at h1

/-- `F(N; t)`: the maximum cardinality of a `t`-admissible subset of `{1, ..., N}`. -/
def maxAdmissibleCard (N t : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (IsAdmissible t)).sup Finset.card

lemma isAdmissible_empty (t : ℕ) : IsAdmissible t ∅ := by
  intro a ha
  simp at ha

lemma card_le_maxAdmissibleCard {N t : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hadm : IsAdmissible t A) :
    A.card ≤ maxAdmissibleCard N t := by
  unfold maxAdmissibleCard
  apply Finset.le_sup (f := Finset.card)
  simp [Finset.mem_filter, Finset.mem_powerset, hsub, hadm]

lemma exists_maxAdmissibleCard (N t : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsAdmissible t A ∧ A.card = maxAdmissibleCard N t := by
  have hne : ((Finset.Icc 1 N).powerset.filter (IsAdmissible t)).Nonempty := by
    refine ⟨∅, ?_⟩
    simp [isAdmissible_empty]
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, hmax.symm⟩

/-! ## Section 2: Parity Sets, Exact Case `t = 1`, and Erdős's Lower Bound for `t ≥ 2` -/

/-- Integers in `{1, ..., N}` with remainder `r` modulo `2`. -/
def paritySet (N r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m => m % 2 = r)

/-- Odd integers in `{1, ..., N}`. -/
abbrev oddsIn (N : ℕ) : Finset ℕ := paritySet N 1

/-- Even integers in `{1, ..., N}`. -/
abbrev evensIn (N : ℕ) : Finset ℕ := paritySet N 0

lemma card_oddsIn (N : ℕ) : (oddsIn N).card = (N + 1) / 2 := by
  have hEq : oddsIn N = (Finset.range ((N + 1) / 2)).image (fun k => 2 * k + 1) := by
    ext m
    simp only [oddsIn, paritySet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, hodd⟩
      refine ⟨m / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    dsimp only at hab
    omega

lemma card_evensIn (N : ℕ) : (evensIn N).card = N / 2 := by
  have hEq : evensIn N = (Finset.range (N / 2)).image (fun k => 2 * (k + 1)) := by
    ext m
    simp only [evensIn, paritySet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, heven⟩
      refine ⟨m / 2 - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    dsimp only at hab
    omega

lemma isAdmissible_oddsIn (N t : ℕ) : IsAdmissible t (oddsIn N) := by
  intro a ha b hb hab _ hdvd
  simp only [oddsIn, paritySet, Finset.mem_filter] at ha hb
  have h2sub : 2 ∣ b - a := by omega
  have h2b : 2 ∣ b := dvd_trans h2sub hdvd
  omega

lemma lower_bound_odds (N t : ℕ) : (N + 1) / 2 ≤ maxAdmissibleCard N t := by
  rw [← card_oddsIn N]
  exact card_le_maxAdmissibleCard (Finset.filter_subset _ _) (isAdmissible_oddsIn N t)

/-- Exact upper bound for `t = 1`: no two consecutive integers may both lie in `A`. -/
lemma card_le_of_isAdmissible_one {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hadm : IsAdmissible 1 A) :
    A.card ≤ (N + 1) / 2 := by
  have hmaps : ∀ a ∈ A, (a - 1) / 2 ∈ Finset.range ((N + 1) / 2) := by
    intro a ha
    have hIcc := hsub ha
    simp only [Finset.mem_Icc] at hIcc
    simp only [Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun a => (a - 1) / 2) A := by
    intro a ha b hb hab
    dsimp only at hab
    have haI := Finset.mem_Icc.mp (hsub ha)
    have hbI := Finset.mem_Icc.mp (hsub hb)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hba : b - a = 1 := by omega
      exact hadm a ha b hb hlt (by omega) (by rw [hba]; exact one_dvd b)
    · have hab' : a - b = 1 := by omega
      exact hadm b hb a ha hgt (by omega) (by rw [hab']; exact one_dvd a)
  calc
    A.card = (A.image (fun a => (a - 1) / 2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((N + 1) / 2)).card := Finset.card_le_card (by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        exact hmaps a ha)
    _ = (N + 1) / 2 := Finset.card_range _

/-- Exact value of `F(N; 1)`. -/
theorem erdos_635_t_eq_one (N : ℕ) : maxAdmissibleCard N 1 = (N + 1) / 2 := by
  apply le_antisymm
  · obtain ⟨A, hsub, hadm, hcard⟩ := exists_maxAdmissibleCard N 1
    rw [← hcard]
    exact card_le_of_isAdmissible_one hsub hadm
  · exact lower_bound_odds N 1

/-- Powers of 2 with odd exponents in `{1, ..., N}`: `{2^(2k+1) ≤ N}`. -/
def oddPow2In (N : ℕ) : Finset ℕ :=
  (Finset.range ((Nat.log 2 N + 1) / 2)).image (fun k => 2 ^ (2 * k + 1))

lemma oddPow2In_subset_Icc {N : ℕ} (hN : 1 ≤ N) : oddPow2In N ⊆ Finset.Icc 1 N := by
  intro x hx
  simp only [oddPow2In, Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  simp only [Finset.mem_Icc]
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
  have hle : 2 * k + 1 ≤ Nat.log 2 N := by omega
  exact le_trans (Nat.pow_le_pow_right (by omega) hle) (Nat.pow_log_le_self 2 (by omega))

lemma oddPow2In_even {N x : ℕ} (hx : x ∈ oddPow2In N) : x % 2 = 0 := by
  simp only [oddPow2In, Finset.mem_image] at hx
  obtain ⟨k, _, rfl⟩ := hx
  rw [pow_succ]
  omega

lemma disjoint_oddsIn_oddPow2In (N : ℕ) : Disjoint (oddsIn N) (oddPow2In N) := by
  rw [Finset.disjoint_left]
  intro x hxO hxP
  simp only [oddsIn, paritySet, Finset.mem_filter] at hxO
  have hev := oddPow2In_even hxP
  omega

lemma card_oddPow2In (N : ℕ) : (oddPow2In N).card = (Nat.log 2 N + 1) / 2 := by
  unfold oddPow2In
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hpow : 2 * a + 1 = 2 * b + 1 := Nat.pow_right_injective (by omega : 2 ≤ 2) hab
    omega

lemma isAdmissible_oddsIn_union_oddPow2In (N : ℕ) :
    IsAdmissible 2 (oddsIn N ∪ oddPow2In N) := by
  intro a ha b hb hab hsub hdvd
  rcases Finset.mem_union.mp ha with haO | haP <;>
  rcases Finset.mem_union.mp hb with hbO | hbP
  · exact isAdmissible_oddsIn N 2 a haO b hbO hab hsub hdvd
  · -- a odd, b = 2^(2k+1): b - a is odd and divides b = 2^(2k+1), so b - a = 1 < 2
    simp only [oddsIn, paritySet, Finset.mem_filter] at haO
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hbP
    have hodd_diff : (2 ^ (2 * k + 1) - a) % 2 = 1 := by
      have h2 : 2 ^ (2 * k + 1) % 2 = 0 := by rw [pow_succ]; omega
      omega
    have hprime_dvd : ∀ p : ℕ, p.Prime → p ∣ (2 ^ (2 * k + 1) - a) → p = 2 := by
      intro p hp hpd
      have h1 : p ∣ 2 ^ (2 * k + 1) := dvd_trans hpd hdvd
      have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h1
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    have hgt1 : 1 < 2 ^ (2 * k + 1) - a := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt1)
    have hp2 : p = 2 := hprime_dvd p hp hpd
    subst hp2
    omega
  · -- a = 2^(2k+1), b odd: b - a is odd and divides a = 2^(2k+1), so b - a = 1 < 2
    simp only [oddsIn, paritySet, Finset.mem_filter] at hbO
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp haP
    have hdvd_a : b - 2 ^ (2 * k + 1) ∣ 2 ^ (2 * k + 1) :=
      (sub_dvd_right_iff_left hab).mp hdvd
    have hodd_diff : (b - 2 ^ (2 * k + 1)) % 2 = 1 := by
      have h2 : 2 ^ (2 * k + 1) % 2 = 0 := by rw [pow_succ]; omega
      omega
    have hgt1 : 1 < b - 2 ^ (2 * k + 1) := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt1)
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (dvd_trans hpd hdvd_a)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst hp2
    omega
  · -- a = 2^(2k+1), b = 2^(2j+1) with k < j
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp haP
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hbP
    have hkj : k < j := by
      have hlt_exp : 2 * k + 1 < 2 * j + 1 :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hab
      omega
    have hexp : 2 * j + 1 = (2 * k + 1) + 2 * (j - k) := by omega
    have hpow_eq : 2 ^ (2 * j + 1) = 2 ^ (2 * k + 1) * 2 ^ (2 * (j - k)) := by
      rw [hexp, pow_add 2 (2 * k + 1) (2 * (j - k))]
    have hdiff : 2 ^ (2 * j + 1) - 2 ^ (2 * k + 1) =
        2 ^ (2 * k + 1) * (2 ^ (2 * (j - k)) - 1) := by
      rw [hpow_eq, Nat.mul_sub_left_distrib (2 ^ (2 * k + 1)) (2 ^ (2 * (j - k))) 1, mul_one]
    rw [hdiff, hpow_eq] at hdvd
    have hpos : 0 < 2 ^ (2 * k + 1) := by positivity
    have hdvd' : 2 ^ (2 * (j - k)) - 1 ∣ 2 ^ (2 * (j - k)) :=
      (Nat.mul_dvd_mul_iff_left hpos).mp hdvd
    have hge4 : 4 ≤ 2 ^ (2 * (j - k)) := by
      have h2 : 2 ≤ 2 * (j - k) := by omega
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * (j - k)) := Nat.pow_le_pow_right (by omega) h2
    have hgt1 : 1 < 2 ^ (2 * (j - k)) - 1 := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt1)
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (dvd_trans hpd hdvd'))
    subst hp2
    have heven_pow : 2 ∣ 2 ^ (2 * (j - k)) := dvd_pow_self 2 (by omega)
    have hodd_sub : (2 ^ (2 * (j - k)) - 1) % 2 = 1 := by omega
    omega

/-- Erdős's lower bound for `t ≥ 2`: `o_t(1)` cannot be replaced by `0`. -/
theorem erdos_635_lower_bound_t_ge_two (N t : ℕ) (ht : 2 ≤ t) (hN : 1 ≤ N) :
    (N + 1) / 2 + (Nat.log 2 N + 1) / 2 ≤ maxAdmissibleCard N t := by
  have hsub : oddsIn N ∪ oddPow2In N ⊆ Finset.Icc 1 N :=
    Finset.union_subset (Finset.filter_subset _ _) (oddPow2In_subset_Icc hN)
  have hadm : IsAdmissible t (oddsIn N ∪ oddPow2In N) :=
    isAdmissible_mono ht (isAdmissible_oddsIn_union_oddPow2In N)
  have hcard : (oddsIn N ∪ oddPow2In N).card = (N + 1) / 2 + (Nat.log 2 N + 1) / 2 := by
    rw [Finset.card_union_of_disjoint (disjoint_oddsIn_oddPow2In N), card_oddsIn, card_oddPow2In]
  rw [← hcard]
  exact card_le_maxAdmissibleCard hsub hadm

/-! ## Section 3: Counting Multiples in Parity Classes & Second-Moment Lemma (Lemma C.4.4) -/

/-- Exact count of even multiples of an odd integer `d` in `{1, ..., N}`. -/
lemma card_even_multiples (N d : ℕ) (hd_pos : 0 < d) (hd_odd : d % 2 = 1) :
    ((evensIn N).filter (fun m => d ∣ m)).card = N / (2 * d) := by
  have hEq : (evensIn N).filter (fun m => d ∣ m) =
      (Finset.range (N / (2 * d))).image (fun k => (2 * d) * (k + 1)) := by
    ext m
    simp only [evensIn, paritySet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hm1, hmN⟩, hmev⟩, ⟨q, rfl⟩⟩
      have hqev : q % 2 = 0 := by
        have h := Nat.mul_mod d q 2
        rw [hmev, hd_odd] at h
        omega
      have hqpos : 0 < q := by
        rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hpos
        · simp at hm1
        · exact hpos
      have hq2_pos : 1 ≤ q / 2 := by omega
      have hq_eq : 2 * (q / 2) = q := by omega
      have hq2_le : q / 2 ≤ N / (2 * d) := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)]
        have hmul : q / 2 * (2 * d) = d * q := by
          calc q / 2 * (2 * d) = d * (2 * (q / 2)) := by ring
            _ = d * q := by rw [hq_eq]
        linarith
      refine ⟨q / 2 - 1, by omega, ?_⟩
      have hsub : q / 2 - 1 + 1 = q / 2 := by omega
      rw [hsub]
      calc (2 * d) * (q / 2) = d * (2 * (q / 2)) := by ring
        _ = d * q := by rw [hq_eq]
    · rintro ⟨k, hk, rfl⟩
      have hk' : (k + 1) * (2 * d) ≤ N := by
        have h1 : k + 1 ≤ N / (2 * d) := hk
        exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mp h1
      have hev : (2 * d * (k + 1)) % 2 = 0 := by
        rw [mul_assoc]
        omega
      refine ⟨⟨⟨?_, by nlinarith⟩, hev⟩, ⟨2 * (k + 1), by ring⟩⟩
      have : 1 ≤ 2 * d := by omega
      nlinarith
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    dsimp only at hab
    have hmul : 0 < 2 * d := by omega
    have := Nat.eq_of_mul_eq_mul_left hmul hab
    omega

/-- Exact count of odd multiples of an odd integer `d` in `{1, ..., N}`. -/
lemma card_odd_multiples (N d : ℕ) (hd_pos : 0 < d) (hd_odd : d % 2 = 1) :
    ((oddsIn N).filter (fun m => d ∣ m)).card = (N / d + 1) / 2 := by
  have hEq : (oddsIn N).filter (fun m => d ∣ m) =
      (Finset.range ((N / d + 1) / 2)).image (fun k => d * (2 * k + 1)) := by
    ext m
    simp only [oddsIn, paritySet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hm1, hmN⟩, hmodd⟩, ⟨q, rfl⟩⟩
      have hqodd : q % 2 = 1 := by
        have h := Nat.mul_mod d q 2
        rw [hmodd, hd_odd] at h
        omega
      have hqle : q ≤ N / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hmN)
      refine ⟨q / 2, by omega, ?_⟩
      have hq_eq : 2 * (q / 2) + 1 = q := by omega
      rw [hq_eq]
    · rintro ⟨k, hk, rfl⟩
      have hle : 2 * k + 1 ≤ N / d := by omega
      have hmul : d * (2 * k + 1) ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd_pos).mp hle
      refine ⟨⟨⟨by nlinarith, hmul⟩, ?_⟩, ⟨2 * k + 1, rfl⟩⟩
      rw [Nat.mul_mod, hd_odd]
      omega
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    dsimp only at hab
    have := Nat.eq_of_mul_eq_mul_left hd_pos hab
    omega

/-- Unified approximation bound `|N_r(d) - N / (2d)| ≤ 1` for odd `d ≥ 1` and `r ∈ {0, 1}`. -/
lemma card_parity_multiples_approx (N r d : ℕ) (hr : r = 0 ∨ r = 1)
    (hd_pos : 0 < d) (hd_odd : d % 2 = 1) :
    |(((paritySet N r).filter (fun m => d ∣ m)).card : ℝ) - (N : ℝ) / (2 * (d : ℝ))| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have h2dR : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  rcases hr with rfl | rfl
  · rw [card_even_multiples N d hd_pos hd_odd]
    have hlo : ((N / (2 * d) : ℕ) : ℝ) * (2 * (d : ℝ)) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N (2 * d)
    have hhi : (N : ℝ) < (((N / (2 * d) : ℕ) : ℝ) + 1) * (2 * (d : ℝ)) := by
      have h := Nat.lt_div_mul_add (a := N) (b := 2 * d) (by omega)
      have h' : N < (N / (2 * d) + 1) * (2 * d) := by
        simpa [add_mul, one_mul] using h
      exact_mod_cast h'
    rw [abs_le]
    constructor
    · have : (N : ℝ) / (2 * (d : ℝ)) < ((N / (2 * d) : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ h2dR).mpr hhi
      linarith
    · have : ((N / (2 * d) : ℕ) : ℝ) ≤ (N : ℝ) / (2 * (d : ℝ)) :=
        (le_div_iff₀ h2dR).mpr hlo
      linarith
  · rw [card_odd_multiples N d hd_pos hd_odd]
    set q := N / d
    have hq_lo : (q : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N d
    have hq_hi : (N : ℝ) < ((q : ℝ) + 1) * (d : ℝ) := by
      have h := Nat.lt_div_mul_add (a := N) (b := d) hd_pos
      have h' : N < (q + 1) * d := by simpa [add_mul, one_mul] using h
      exact_mod_cast h'
    have hdiv_lo : (q : ℝ) / 2 ≤ ((q + 1) / 2 : ℕ) := by
      have : q ≤ 2 * ((q + 1) / 2) := by omega
      have hR : (q : ℝ) ≤ 2 * (((q + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hdiv_hi : (((q + 1) / 2 : ℕ) : ℝ) ≤ ((q : ℝ) + 1) / 2 := by
      have : 2 * ((q + 1) / 2) ≤ q + 1 := by omega
      have hR : 2 * (((q + 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hNd_lo : (q : ℝ) / 2 ≤ (N : ℝ) / (2 * (d : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) h2dR]
      nlinarith
    have hNd_hi : (N : ℝ) / (2 * (d : ℝ)) < ((q : ℝ) + 1) / 2 := by
      rw [div_lt_div_iff₀ h2dR (by positivity)]
      nlinarith
    rw [abs_le]
    constructor <;> linarith

/-- Number of primes in `P` dividing `m`. -/
def omegaP (P : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ m then (1 : ℝ) else 0

/-- Reciprocal sum `κ = ∑_{p ∈ P} 1/p`. -/
noncomputable def kappa (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, (1 : ℝ) / (p : ℝ)

lemma kappa_nonneg (P : Finset ℕ) : 0 ≤ kappa P := by
  unfold kappa
  apply Finset.sum_nonneg
  intro p _
  positivity

lemma kappa_le_card_div_three {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 2 = 1) :
    kappa P ≤ (P.card : ℝ) / 3 := by
  unfold kappa
  calc
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ P, (1 : ℝ) / 3 := by
      apply Finset.sum_le_sum
      intro p hp
      have ⟨hpr, hodd⟩ := hP p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have : 3 ≤ p := by
          have := hpr.two_le
          omega
        exact_mod_cast this
      exact one_div_le_one_div_of_le (by positivity) hp3
    _ = (P.card : ℝ) / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Second-moment variance bound (Lemma C.4.4 of arXiv:2608.16977) on `paritySet N r`. -/
lemma second_moment_parity (N r : ℕ) (hr : r = 0 ∨ r = 1)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p % 2 = 1) :
    ∑ m ∈ paritySet N r, (omegaP P m - kappa P) ^ 2 ≤
      (N : ℝ) * kappa P / 2 + 2 * (P.card : ℝ) ^ 2 := by
  set M := paritySet N r
  set κ := kappa P
  -- Define count of multiples of d in M and error δ d
  let cnt : ℕ → ℝ := fun d => ((M.filter (fun m => d ∣ m)).card : ℝ)
  let δ : ℕ → ℝ := fun d => cnt d - (N : ℝ) / (2 * (d : ℝ))
  have hcnt_eq : ∀ d, cnt d = (N : ℝ) / (2 * (d : ℝ)) + δ d := fun d => by simp [δ]
  have hδ_le : ∀ d, 0 < d → d % 2 = 1 → |δ d| ≤ 1 := fun d hd1 hd2 =>
    card_parity_multiples_approx N r d hr hd1 hd2
  -- Helper: sum of indicator over M equals cnt
  have hsum_ind : ∀ d, ∑ m ∈ M, (if d ∣ m then (1 : ℝ) else 0) = cnt d := by
    intro d
    simp [cnt, Finset.sum_boole]
  -- Expand ∑_{m ∈ M} ω_P(m)
  have hsum_ω : ∑ m ∈ M, omegaP P m = ∑ p ∈ P, cnt p := by
    unfold omegaP
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => hsum_ind p
  -- Expand ∑_{m ∈ M} ω_P(m)^2 = ∑_{p ∈ P} cnt p + ∑_{p ∈ P} ∑_{q ∈ P.erase p} cnt (p * q)
  have hsum_ω2 : ∑ m ∈ M, (omegaP P m) ^ 2 =
      (∑ p ∈ P, cnt p) + ∑ p ∈ P, ∑ q ∈ P.erase p, cnt (p * q) := by
    have hsq : ∀ m ∈ M, (omegaP P m) ^ 2 =
        (∑ p ∈ P, if p ∣ m then (1 : ℝ) else 0) +
        ∑ p ∈ P, ∑ q ∈ P.erase p, if p * q ∣ m then (1 : ℝ) else 0 := by
      intro m _
      unfold omegaP
      rw [sq, Finset.sum_mul]
      have h1 : ∀ p ∈ P,
          (if p ∣ m then (1 : ℝ) else 0) * (∑ q ∈ P, if q ∣ m then (1 : ℝ) else 0) =
          (if p ∣ m then (1 : ℝ) else 0) +
          ∑ q ∈ P.erase p, if p * q ∣ m then (1 : ℝ) else 0 := by
        intro p hp
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hp]
        congr 1
        · split_ifs <;> ring
        · refine Finset.sum_congr rfl fun q hq => ?_
          have hqp : q ≠ p := Finset.ne_of_mem_erase hq
          have hqP : q ∈ P := Finset.mem_of_mem_erase hq
          have hcop : Nat.Coprime p q :=
            (Nat.coprime_primes (hP p hp).1 (hP q hqP).1).mpr hqp.symm
          have hiff : p * q ∣ m ↔ p ∣ m ∧ q ∣ m :=
            ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩,
             fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
          by_cases hpm : p ∣ m <;> by_cases hqm : q ∣ m <;> simp [hiff, hpm, hqm]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => hsum_ind p
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => hsum_ind (p * q)
  -- Card of M equals cnt 1
  have hM_card : (M.card : ℝ) = cnt 1 := by
    simp [cnt]
  -- Expand the LHS
  have hLHS : ∑ m ∈ M, (omegaP P m - κ) ^ 2 =
      (∑ p ∈ P, ∑ q ∈ P.erase p, cnt (p * q)) + (1 - 2 * κ) * (∑ p ∈ P, cnt p) + κ ^ 2 * cnt 1 := by
    have hstep : ∀ m ∈ M, (omegaP P m - κ) ^ 2 =
        (omegaP P m) ^ 2 - 2 * κ * omegaP P m + κ ^ 2 := fun m _ => by ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum_ω2, hsum_ω, hM_card]
    ring
  -- Separate main term and error term using hcnt_eq
  have hmain_pq : ∑ p ∈ P, ∑ q ∈ P.erase p, (N : ℝ) / (2 * ((p * q : ℕ) : ℝ)) =
      (N : ℝ) / 2 * (κ ^ 2 - ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) := by
    have h1 : ∑ p ∈ P, ∑ q ∈ P.erase p, (1 : ℝ) / ((p : ℝ) * (q : ℝ)) =
        κ ^ 2 - ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
      have hsq : κ ^ 2 = ∑ p ∈ P, ∑ q ∈ P, (1 : ℝ) / ((p : ℝ) * (q : ℝ)) := by
        unfold κ kappa
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsq]
      have hsplit : ∑ p ∈ P, ∑ q ∈ P, (1 : ℝ) / ((p : ℝ) * (q : ℝ)) =
          (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) +
          ∑ p ∈ P, ∑ q ∈ P.erase p, (1 : ℝ) / ((p : ℝ) * (q : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.add_sum_erase _ _ hp]
        congr 1; ring
      linarith
    calc
      ∑ p ∈ P, ∑ q ∈ P.erase p, (N : ℝ) / (2 * ((p * q : ℕ) : ℝ))
          = ∑ p ∈ P, ∑ q ∈ P.erase p, ((N : ℝ) / 2) * ((1 : ℝ) / ((p : ℝ) * (q : ℝ))) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            push_cast; ring
      _ = (N : ℝ) / 2 * ∑ p ∈ P, ∑ q ∈ P.erase p, (1 : ℝ) / ((p : ℝ) * (q : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
      _ = (N : ℝ) / 2 * (κ ^ 2 - ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) := by rw [h1]
  have hmain_p : ∑ p ∈ P, (N : ℝ) / (2 * (p : ℝ)) = (N : ℝ) / 2 * κ := by
    unfold κ kappa
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  let E : ℝ := (∑ p ∈ P, ∑ q ∈ P.erase p, δ (p * q)) +
      (1 - 2 * κ) * (∑ p ∈ P, δ p) + κ ^ 2 * δ 1
  have hdecomp : ∑ m ∈ M, (omegaP P m - κ) ^ 2 =
      (N : ℝ) * κ / 2 - (N : ℝ) / 2 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) + E := by
    rw [hLHS]
    have hpq_split : ∑ p ∈ P, ∑ q ∈ P.erase p, cnt (p * q) =
        (∑ p ∈ P, ∑ q ∈ P.erase p, (N : ℝ) / (2 * ((p * q : ℕ) : ℝ))) +
        (∑ p ∈ P, ∑ q ∈ P.erase p, δ (p * q)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => hcnt_eq (p * q)
    have hp_split : ∑ p ∈ P, cnt p =
        (∑ p ∈ P, (N : ℝ) / (2 * (p : ℝ))) + (∑ p ∈ P, δ p) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => hcnt_eq p
    rw [hpq_split, hp_split, hcnt_eq 1, hmain_pq, hmain_p]
    simp only [E, Nat.cast_one, mul_one]
    ring
  -- Bound the error term E
  have hE1 : |∑ p ∈ P, ∑ q ∈ P.erase p, δ (p * q)| ≤ (P.card : ℝ) ^ 2 - (P.card : ℝ) := by
    calc
      |∑ p ∈ P, ∑ q ∈ P.erase p, δ (p * q)|
          ≤ ∑ p ∈ P, |∑ q ∈ P.erase p, δ (p * q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P, ∑ q ∈ P.erase p, |δ (p * q)| :=
            Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P, ∑ _q ∈ P.erase p, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
            have hqP : q ∈ P := Finset.mem_of_mem_erase hq
            have hp_pos : 0 < p := (hP p hp).1.pos
            have hq_pos : 0 < q := (hP q hqP).1.pos
            have hpq_odd : (p * q) % 2 = 1 := by
              rw [Nat.mul_mod, (hP p hp).2, (hP q hqP).2]
            exact hδ_le (p * q) (Nat.mul_pos hp_pos hq_pos) hpq_odd
      _ = (P.card : ℝ) ^ 2 - (P.card : ℝ) := by
            have hinner : ∀ p ∈ P, ∑ _q ∈ P.erase p, (1 : ℝ) = (P.card : ℝ) - 1 := by
              intro p hp
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hp]
              have hpos : 1 ≤ P.card := Finset.one_le_card.mpr ⟨p, hp⟩
              rw [Nat.cast_sub hpos, Nat.cast_one]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
            ring
  have hE2 : |(1 - 2 * κ) * (∑ p ∈ P, δ p)| ≤ (1 + 2 * κ) * (P.card : ℝ) := by
    rw [abs_mul]
    have hκ0 : 0 ≤ κ := kappa_nonneg P
    have ha : |1 - 2 * κ| ≤ 1 + 2 * κ := by
      rw [abs_le]
      constructor <;> linarith
    have hb : |∑ p ∈ P, δ p| ≤ (P.card : ℝ) := by
      calc
        |∑ p ∈ P, δ p| ≤ ∑ p ∈ P, |δ p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P, (1 : ℝ) := Finset.sum_le_sum fun p hp =>
            hδ_le p (hP p hp).1.pos (hP p hp).2
        _ = (P.card : ℝ) := by simp
    exact mul_le_mul ha hb (abs_nonneg _) (by linarith)
  have hE3 : |κ ^ 2 * δ 1| ≤ κ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg κ)]
    have h1 := hδ_le 1 (by omega) (by omega)
    nlinarith [sq_nonneg κ]
  have hE_le : E ≤ 2 * (P.card : ℝ) ^ 2 := by
    have hκ_le : κ ≤ (P.card : ℝ) / 3 := kappa_le_card_div_three hP
    have hκ_nn : 0 ≤ κ := kappa_nonneg P
    have hcard_nn : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    have hEabs : |E| ≤ ((P.card : ℝ) ^ 2 - (P.card : ℝ)) + (1 + 2 * κ) * (P.card : ℝ) + κ ^ 2 := by
      calc
        |E| ≤ |(∑ p ∈ P, ∑ q ∈ P.erase p, δ (p * q)) + (1 - 2 * κ) * (∑ p ∈ P, δ p)| +
              |κ ^ 2 * δ 1| := abs_add_le _ _
        _ ≤ |∑ p ∈ P, ∑ q ∈ P.erase p, δ (p * q)| + |(1 - 2 * κ) * (∑ p ∈ P, δ p)| +
              |κ ^ 2 * δ 1| := by gcongr; exact abs_add_le _ _
        _ ≤ _ := by linarith
    have hE_le_abs : E ≤ |E| := le_abs_self E
    nlinarith
  have hsq_nonneg : 0 ≤ (N : ℝ) / 2 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro p _; positivity
  rw [hdecomp]
  linarith

/-! ## Section 4: Injection & Cauchy–Schwarz Upper Bound for Any Odd Prime Set `P` -/

/-- Key injection: for each odd prime `p ≥ t`, every even `a ∈ A` divisible by `p` maps
injectively via `a ↦ a - p` to an odd `b ∈ {1, ..., N} \ A` divisible by `p`. -/
lemma even_multiples_le_missing_odd_multiples {N t p : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hadm : IsAdmissible t A)
    (hp_odd : p % 2 = 1) (hp_t : t ≤ p) :
    ((A.filter (fun m => m % 2 = 0)).filter (fun m => p ∣ m)).card ≤
      (((oddsIn N \ A).filter (fun m => p ∣ m))).card := by
  let S := (A.filter (fun m => m % 2 = 0)).filter (fun m => p ∣ m)
  let T := (oddsIn N \ A).filter (fun m => p ∣ m)
  have hmaps : ∀ a ∈ S, a - p ∈ T := by
    intro a ha
    simp only [S, Finset.mem_filter] at ha
    obtain ⟨⟨haA, haev⟩, hpda⟩ := ha
    have haI := Finset.mem_Icc.mp (hsub haA)
    obtain ⟨q, rfl⟩ := hpda
    have hq_pos : 0 < q := by
      rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hpos
      · simp at haI
      · exact hpos
    have hq_ev : q % 2 = 0 := by
      have h := Nat.mul_mod p q 2
      rw [haev, hp_odd] at h
      omega
    have hq2 : 2 ≤ q := by omega
    have hp_pos : 0 < p := by omega
    have hmul_eq : p * q - p = p * (q - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    have hlt : p * q - p < p * q := by
      rw [hmul_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
    have hge1 : 1 ≤ p * q - p := by
      rw [hmul_eq]
      exact Nat.mul_pos hp_pos (by omega)
    have hleN : p * q - p ≤ N := le_trans (Nat.sub_le _ _) haI.2
    have hp_le : p ≤ p * q := Nat.le_mul_of_pos_right p hq_pos
    have hodd : (p * q - p) % 2 = 1 := by omega
    have hnotA : p * q - p ∉ A := by
      intro hmem
      have hdiff : p * q - (p * q - p) = p := by omega
      exact hadm (p * q - p) hmem (p * q) haA hlt (by omega) (by rw [hdiff]; exact dvd_mul_right p q)
    have hp_dvd : p ∣ p * q - p := ⟨q - 1, hmul_eq⟩
    simp only [T, oddsIn, paritySet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    exact ⟨⟨⟨⟨hge1, hleN⟩, hodd⟩, hnotA⟩, hp_dvd⟩
  have hinj : Set.InjOn (fun a => a - p) S := by
    intro a ha b hb hab
    dsimp only at hab
    rw [Finset.mem_coe] at ha hb
    simp only [S, Finset.mem_filter] at ha hb
    have ha_ge : p ≤ a := Nat.le_of_dvd (Finset.mem_Icc.mp (hsub ha.1.1)).1 ha.2
    have hb_ge : p ≤ b := Nat.le_of_dvd (Finset.mem_Icc.mp (hsub hb.1.1)).1 hb.2
    omega
  calc
    S.card = (S.image (fun a => a - p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact hmaps a ha)

/-- Master weighted inequality for any finite set `P` of odd primes `≥ t`. -/
lemma card_le_of_prime_set {N t : ℕ} {A P : Finset ℕ}
    (hN2 : 2 ≤ N)
    (hsub : A ⊆ Finset.Icc 1 N) (hadm : IsAdmissible t A)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 2 = 1 ∧ t ≤ p)
    (hκ_pos : 0 < kappa P)
    (hP_small : 2 * (P.card : ℝ) ^ 2 ≤ (N : ℝ) * kappa P / 2) :
    (A.card : ℝ) ≤ ((N + 1) / 2 : ℕ) + (N : ℝ) * Real.sqrt (3 / kappa P) := by
  set A_even := A.filter (fun m => m % 2 = 0)
  set A_odd := A.filter (fun m => m % 2 = 1)
  set B_odd := oddsIn N \ A
  set κ := kappa P
  have hP' : ∀ p ∈ P, p.Prime ∧ p % 2 = 1 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  -- Weighted sum inequality (equation 13 in arXiv:2608.16977)
  have hsum_le : ∑ a ∈ A_even, omegaP P a ≤ ∑ b ∈ B_odd, omegaP P b := by
    unfold omegaP
    rw [Finset.sum_comm, Finset.sum_comm (s := B_odd)]
    apply Finset.sum_le_sum
    intro p hp
    simp only [Finset.sum_boole]
    exact_mod_cast even_multiples_le_missing_odd_multiples hsub hadm (hP p hp).2.1 (hP p hp).2.2
  -- Subtract κ from each summand
  set x : ℝ := (A_even.card : ℝ)
  set y : ℝ := (B_odd.card : ℝ)
  have hdiff_le : κ * (x - y) ≤
      (∑ b ∈ B_odd, (omegaP P b - κ)) - (∑ a ∈ A_even, (omegaP P a - κ)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, x, y]
    linarith
  -- Cauchy-Schwarz on B_odd and A_even
  have hCS_B : ∑ b ∈ B_odd, (omegaP P b - κ) ≤ Real.sqrt y * Real.sqrt ((N : ℝ) * κ) := by
    have h1 : (∑ b ∈ B_odd, (omegaP P b - κ)) ^ 2 ≤
        y * ∑ b ∈ B_odd, (omegaP P b - κ) ^ 2 := by
      simpa [y] using sq_sum_le_card_mul_sum_sq (s := B_odd) (f := fun b => omegaP P b - κ)
    have h2 : ∑ b ∈ B_odd, (omegaP P b - κ) ^ 2 ≤ (N : ℝ) * κ := by
      calc
        ∑ b ∈ B_odd, (omegaP P b - κ) ^ 2
            ≤ ∑ b ∈ oddsIn N, (omegaP P b - κ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => sq_nonneg _
        _ ≤ (N : ℝ) * κ / 2 + 2 * (P.card : ℝ) ^ 2 := second_moment_parity N 1 (Or.inr rfl) hP'
        _ ≤ (N : ℝ) * κ := by linarith
    have h3 : (∑ b ∈ B_odd, (omegaP P b - κ)) ^ 2 ≤ y * ((N : ℝ) * κ) :=
      le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have h4 := Real.le_sqrt_of_sq_le h3
    rwa [Real.sqrt_mul (Nat.cast_nonneg _)] at h4
  have hCS_A : -(∑ a ∈ A_even, (omegaP P a - κ)) ≤ Real.sqrt x * Real.sqrt ((N : ℝ) * κ) := by
    have hA_sub : A_even ⊆ evensIn N := by
      intro a ha
      simp only [A_even, evensIn, paritySet, Finset.mem_filter] at ha ⊢
      exact ⟨hsub ha.1, ha.2⟩
    have h1 : (-(∑ a ∈ A_even, (omegaP P a - κ))) ^ 2 ≤
        x * ∑ a ∈ A_even, (omegaP P a - κ) ^ 2 := by
      rw [neg_sq]
      simpa [x] using sq_sum_le_card_mul_sum_sq (s := A_even) (f := fun a => omegaP P a - κ)
    have h2 : ∑ a ∈ A_even, (omegaP P a - κ) ^ 2 ≤ (N : ℝ) * κ := by
      calc
        ∑ a ∈ A_even, (omegaP P a - κ) ^ 2
            ≤ ∑ a ∈ evensIn N, (omegaP P a - κ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => sq_nonneg _
        _ ≤ (N : ℝ) * κ / 2 + 2 * (P.card : ℝ) ^ 2 := second_moment_parity N 0 (Or.inl rfl) hP'
        _ ≤ (N : ℝ) * κ := by linarith
    have h3 : (-(∑ a ∈ A_even, (omegaP P a - κ))) ^ 2 ≤ x * ((N : ℝ) * κ) :=
      le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    have h4 := Real.le_sqrt_of_sq_le h3
    rwa [Real.sqrt_mul (Nat.cast_nonneg _)] at h4
  -- Bound √x + √y ≤ √(3N)
  have hx_le : x ≤ (N : ℝ) / 2 := by
    have hA_sub : A_even ⊆ evensIn N := fun a ha => by
      simp only [A_even, evensIn, paritySet, Finset.mem_filter] at ha ⊢
      exact ⟨hsub ha.1, ha.2⟩
    have hcard : A_even.card ≤ N / 2 := by
      rw [← card_evensIn N]
      exact Finset.card_le_card hA_sub
    have hR : x ≤ ((N / 2 : ℕ) : ℝ) := by
      change (A_even.card : ℝ) ≤ ((N / 2 : ℕ) : ℝ)
      exact_mod_cast hcard
    have hdiv : ((N / 2 : ℕ) : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N 2
    linarith
  have hy_le : y ≤ ((N : ℝ) + 1) / 2 := by
    have hcard : B_odd.card ≤ (N + 1) / 2 := by
      rw [← card_oddsIn N]
      exact Finset.card_le_card Finset.sdiff_subset
    have hR : y ≤ (((N + 1) / 2 : ℕ) : ℝ) := by
      change (B_odd.card : ℝ) ≤ (((N + 1) / 2 : ℕ) : ℝ)
      exact_mod_cast hcard
    have hdiv : (((N + 1) / 2 : ℕ) : ℝ) * 2 ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (N + 1) 2
    push_cast at hdiv
    linarith
  have hsqrt_xy : Real.sqrt x + Real.sqrt y ≤ Real.sqrt (3 * (N : ℝ)) := by
    have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ 3 * (N : ℝ) := by
      have h1 : (Real.sqrt x + Real.sqrt y) ^ 2 ≤ 2 * (x + y) := by
        have hdiff_sq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
        have hx0 : 0 ≤ x := Nat.cast_nonneg _
        have hy0 : 0 ≤ y := Nat.cast_nonneg _
        nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  -- Combine into x - y ≤ N * √(3 / κ)
  have hxy_bound : x - y ≤ (N : ℝ) * Real.sqrt (3 / κ) := by
    have h1 : κ * (x - y) ≤ (Real.sqrt x + Real.sqrt y) * Real.sqrt ((N : ℝ) * κ) := by
      linarith
    have h2 : κ * (x - y) ≤ Real.sqrt (3 * (N : ℝ)) * Real.sqrt ((N : ℝ) * κ) :=
      le_trans h1 (mul_le_mul_of_nonneg_right hsqrt_xy (Real.sqrt_nonneg _))
    have h3 : Real.sqrt (3 * (N : ℝ)) * Real.sqrt ((N : ℝ) * κ) =
        κ * ((N : ℝ) * Real.sqrt (3 / κ)) := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 3 * (N : ℝ))]
      have harg : 3 * (N : ℝ) * ((N : ℝ) * κ) = (κ * (N : ℝ)) ^ 2 * (3 / κ) := by
        field_simp
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [h3] at h2
    exact le_of_mul_le_mul_left h2 hκ_pos
  -- Relate A.card to (N + 1) / 2 - y + x
  have hcard_rel : (A.card : ℝ) = (((N + 1) / 2 : ℕ) : ℝ) + (x - y) := by
    have hA_split : A.card = A_even.card + A_odd.card := by
      have hU : A = A_even ∪ A_odd := by
        ext m
        simp only [A_even, A_odd, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hm
          rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
          · exact Or.inl ⟨hm, h0⟩
          · exact Or.inr ⟨hm, h1⟩
        · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
      have hD : Disjoint A_even A_odd := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [A_even, A_odd, Finset.mem_filter] at hm1 hm2
        omega
      rw [hU, Finset.card_union_of_disjoint hD]
    have hO_split : (oddsIn N).card = A_odd.card + B_odd.card := by
      have hAodd_eq : A_odd = oddsIn N ∩ A := by
        ext m
        simp only [A_odd, oddsIn, paritySet, Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨hmA, hmodd⟩; exact ⟨⟨hsub hmA, hmodd⟩, hmA⟩
        · rintro ⟨⟨_, hmodd⟩, hmA⟩; exact ⟨hmA, hmodd⟩
      have h := Finset.card_sdiff_add_card_inter (oddsIn N) A
      rw [← hAodd_eq] at h
      change B_odd.card + A_odd.card = (oddsIn N).card at h
      omega
    rw [card_oddsIn N] at hO_split
    have h1 : (A.card : ℝ) = x + (A_odd.card : ℝ) := by
      change (A.card : ℝ) = (A_even.card : ℝ) + (A_odd.card : ℝ)
      exact_mod_cast hA_split
    have h2 : (((N + 1) / 2 : ℕ) : ℝ) = (A_odd.card : ℝ) + y := by
      change (((N + 1) / 2 : ℕ) : ℝ) = (A_odd.card : ℝ) + (B_odd.card : ℝ)
      exact_mod_cast hO_split
    linarith
  linarith

/-! ## Section 5: Elementary Lower Bound `∑_{p ≤ z} 1/p ≥ log (log (z + 1)) - 2` -/

/-- Elementary harmonic lower bound: `log (z + 1) ≤ ∑_{m=1}^z 1/m`. -/
lemma log_succ_le_harmonic (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) := by
  induction z with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
      have h := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have heq : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by field_simp; ring
      linarith
    push_cast
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    linarith

/-- Finite Euler product upper bound for the harmonic sum `∑_{m=1}^z 1/m`. -/
lemma harmonic_le_euler_prod (z : ℕ) :
    ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) ≤
      ∏ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
  set P := (Finset.Icc 2 z).filter Nat.Prime
  -- Step 1: ∑_{m=1}^z 1/m ≤ ∏_{p ∈ P} ∑_{k=0}^z (1/p)^k
  have h1 : ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) ≤
      ∏ p ∈ P, ∑ k ∈ Finset.range (z + 1), ((p : ℝ)⁻¹) ^ k := by
    rw [Finset.prod_sum]
    let f : ℕ → ∀ p ∈ P, ℕ := fun m p _ => m.factorization p
    have hmaps : ∀ m ∈ Finset.Icc 1 z, f m ∈ P.pi (fun _ => Finset.range (z + 1)) := by
      intro m hm
      rw [Finset.mem_pi]
      intro p hp
      rw [Finset.mem_range]
      simp only [Finset.mem_Icc] at hm
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hle : m.factorization p < m := Nat.factorization_lt p (by omega)
      dsimp only [f]
      omega
    have hprod_eq : ∀ m ∈ Finset.Icc 1 z,
        ∏ p ∈ P.attach, p.1 ^ (f m p.1 p.2) = m := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      have hsupp : m.factorization.support ⊆ P := by
        intro p hp
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
        simp only [P, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp.1.two_le, le_trans (Nat.le_of_dvd (by omega) hp.2.1) hm.2⟩, hp.1⟩
      calc
        ∏ p ∈ P.attach, p.1 ^ (f m p.1 p.2)
            = ∏ p ∈ P, p ^ (m.factorization p) :=
              Finset.prod_attach P (fun p => p ^ (m.factorization p))
        _ = ∏ p ∈ m.factorization.support, p ^ (m.factorization p) := by
              symm
              apply Finset.prod_subset hsupp
              intro p _ hpnot
              rw [Finsupp.notMem_support_iff] at hpnot
              simp [hpnot]
        _ = m := by
              simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm0
    have hinj : Set.InjOn f (Finset.Icc 1 z) := by
      intro m₁ hm₁ m₂ hm₂ hfeq
      rw [← hprod_eq m₁ hm₁, ← hprod_eq m₂ hm₂]
      exact Finset.prod_congr rfl fun p _ => by
        have := congrFun (congrFun hfeq p.1) p.2
        rw [this]
    have hterm : ∀ m ∈ Finset.Icc 1 z,
        (1 : ℝ) / (m : ℝ) = ∏ p ∈ P.attach, ((p.1 : ℝ)⁻¹) ^ (f m p.1 p.2) := by
      intro m hm
      have hNat := hprod_eq m hm
      have hR : (m : ℝ) = ∏ p ∈ P.attach, (p.1 : ℝ) ^ (f m p.1 p.2) := by
        exact_mod_cast hNat.symm
      rw [one_div, hR, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p _ => by rw [inv_pow]
    calc
      ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ)
          = ∑ m ∈ Finset.Icc 1 z, ∏ p ∈ P.attach, ((p.1 : ℝ)⁻¹) ^ (f m p.1 p.2) :=
            Finset.sum_congr rfl hterm
      _ = ∑ g ∈ (Finset.Icc 1 z).image f, ∏ p ∈ P.attach, ((p.1 : ℝ)⁻¹) ^ (g p.1 p.2) := by
            rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ g ∈ P.pi (fun _ => Finset.range (z + 1)),
            ∏ p ∈ P.attach, ((p.1 : ℝ)⁻¹) ^ (g p.1 p.2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro g hg
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hg
              exact hmaps m hm
            · intro g _ _
              exact Finset.prod_nonneg fun p _ => by positivity
  -- Step 2: Each finite geometric sum is ≤ (1 - p⁻¹)⁻¹
  refine le_trans h1 ?_
  apply Finset.prod_le_prod₀
  · intro p _; exact Finset.sum_nonneg fun k _ => by positivity
  · intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hlt1 : (p : ℝ)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith
    have hne1 : (p : ℝ)⁻¹ ≠ 1 := ne_of_lt hlt1
    rw [geom_sum_eq hne1]
    have hpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    have hnn : 0 ≤ ((p : ℝ)⁻¹) ^ (z + 1) := by positivity
    have heq : (((p : ℝ)⁻¹) ^ (z + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
        (1 - ((p : ℝ)⁻¹) ^ (z + 1)) / (1 - (p : ℝ)⁻¹) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    rw [heq, inv_eq_one_div (1 - (p : ℝ)⁻¹)]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos)

/-- Elementary inequality: `- log (1 - x) ≤ x + 2 * x^2` for `x ≤ 1/2`. -/
lemma neg_log_one_sub_le {x : ℝ} (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hinv : -Real.log (1 - x) = Real.log ((1 - x)⁻¹) := by rw [Real.log_inv]
  rw [hinv]
  have hlog : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  have halg : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
    rw [← one_div]
    have hmul : 1 - (1 - x) ≤ (x + 2 * x ^ 2) * (1 - x) := by nlinarith
    have := (div_le_iff₀ h1x).mpr (by linarith : 1 ≤ (x + 2 * x ^ 2 + 1) * (1 - x))
    linarith
  linarith

/-- Telescoping bound `∑_{n=2}^z 1 / n^2 ≤ 1`. -/
lemma sum_inv_sq_le_one (z : ℕ) :
    ∑ n ∈ Finset.Icc 2 z, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  have h1 : ∑ n ∈ Finset.Icc 2 z, (1 : ℝ) / (n : ℝ) ^ 2 ≤
      ∑ n ∈ Finset.Icc 2 z, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hdiff : (1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ) =
        1 / ((n : ℝ) * ((n : ℝ) - 1)) := by field_simp; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine le_trans h1 ?_
  induction z with
  | zero => simp
  | succ k ih =>
    rcases lt_or_ge k 1 with hk0 | hk1
    · have hk : k = 0 := by omega
      subst hk; simp
    · rcases eq_or_lt_of_le hk1 with rfl | hk2
      · norm_num
      · -- Telescoping identity: ∑_{n=2}^{k+1} (1/(n-1) - 1/n) = 1 - 1/(k+1) ≤ 1
        have htele : ∀ m : ℕ, 1 ≤ m →
            ∑ n ∈ Finset.Icc 2 m, ((1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ)) =
              1 - (1 : ℝ) / (m : ℝ) := by
          intro m hm
          induction m with
          | zero => omega
          | succ j ihj =>
            rcases eq_or_lt_of_le hm with h0 | hpos
            · have hj : j = 0 := by omega
              subst hj; simp
            · have hIcc : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
                ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), ihj (by omega)]
              push_cast; ring
        rw [htele (k + 1) (by omega)]
        have : (0 : ℝ) ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
        linarith

/-- Completely elementary Mertens-type lower bound: for every `z ≥ 2`,
`log (log (z + 1)) - 2 ≤ ∑_{p ≤ z, prime} 1/p`. -/
lemma log_log_sub_two_le_sum_prime_inv (z : ℕ) (hz : 2 ≤ z) :
    Real.log (Real.log ((z : ℝ) + 1)) - 2 ≤
      ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  set P := (Finset.Icc 2 z).filter Nat.Prime
  have hlog_pos : 0 < Real.log ((z : ℝ) + 1) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hprod_pos : ∀ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have h1 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hp2
    have h2 : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    exact ne_of_gt (inv_pos.mpr h2)
  have h1 : Real.log (Real.log ((z : ℝ) + 1)) ≤
      Real.log (∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹) := by
    apply Real.log_le_log hlog_pos
    exact le_trans (log_succ_le_harmonic z) (harmonic_le_euler_prod z)
  rw [Real.log_prod hprod_pos] at h1
  have h2 : ∑ p ∈ P, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 2 := by
    have hpt : ∀ p ∈ P, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤
        (1 : ℝ) / (p : ℝ) + 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      intro p hp
      rw [Real.log_inv]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have hx1 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hp2
      have h := neg_log_one_sub_le hx1
      simpa [one_div, inv_pow] using h
    calc
      ∑ p ∈ P, Real.log ((1 - (p : ℝ)⁻¹)⁻¹)
          ≤ ∑ p ∈ P, ((1 : ℝ) / (p : ℝ) + 2 * ((1 : ℝ) / (p : ℝ) ^ 2)) :=
            Finset.sum_le_sum hpt
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 2 * ∑ n ∈ Finset.Icc 2 z, (1 : ℝ) / (n : ℝ) ^ 2 := by
            gcongr
            exact Finset.filter_subset _ _
      _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 2 := by
            have := sum_inv_sq_le_one z
            linarith
  linarith

/-- Odd primes in `(max 2 t, z]` (i.e. `p.Prime ∧ p % 2 = 1 ∧ t ≤ p ∧ p ≤ z`). -/
def oddPrimesIn (t z : ℕ) : Finset ℕ :=
  (Finset.Icc (max 3 t) z).filter Nat.Prime

lemma oddPrimesIn_spec {t z p : ℕ} (hp : p ∈ oddPrimesIn t z) :
    p.Prime ∧ p % 2 = 1 ∧ t ≤ p ∧ p ≤ z := by
  simp only [oddPrimesIn, Finset.mem_filter, Finset.mem_Icc] at hp
  have hge3 : 3 ≤ p := le_trans (le_max_left 3 t) hp.1.1
  have hodd : p % 2 = 1 := by
    rcases hp.2.eq_two_or_odd with rfl | h
    · omega
    · exact h
  exact ⟨hp.2, hodd, le_trans (le_max_right 3 t) hp.1.1, hp.1.2⟩

lemma card_oddPrimesIn_le (t z : ℕ) : (oddPrimesIn t z).card ≤ z := by
  calc
    (oddPrimesIn t z).card ≤ (Finset.Icc (max 3 t) z).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = z + 1 - max 3 t := Nat.card_Icc _ _
    _ ≤ z := by omega

/-- Lower bound on `kappa (oddPrimesIn t z)` relative to `log (log (z + 1))`. -/
lemma kappa_oddPrimesIn_ge (t z : ℕ) (hz : max 3 t ≤ z) :
    Real.log (Real.log ((z : ℝ) + 1)) - (2 + (max 3 t : ℝ)) ≤ kappa (oddPrimesIn t z) := by
  have hz2 : 2 ≤ z := by omega
  have hfull := log_log_sub_two_le_sum_prime_inv z hz2
  set Pfull := (Finset.Icc 2 z).filter Nat.Prime
  set Psmall := (Finset.Icc 2 (max 3 t - 1)).filter Nat.Prime
  have hsplit : Pfull = Psmall ∪ oddPrimesIn t z := by
    ext p
    simp only [Pfull, Psmall, oddPrimesIn, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h2, hle⟩, hpr⟩
      by_cases h : p < max 3 t
      · left; exact ⟨⟨h2, by omega⟩, hpr⟩
      · right; exact ⟨⟨by omega, hle⟩, hpr⟩
    · rintro (⟨⟨h2, hle⟩, hpr⟩ | ⟨⟨hge, hle⟩, hpr⟩)
      · exact ⟨⟨h2, by omega⟩, hpr⟩
      · exact ⟨⟨by omega, hle⟩, hpr⟩
  have hdisj : Disjoint Psmall (oddPrimesIn t z) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Psmall, oddPrimesIn, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
    omega
  have hsum_eq : ∑ p ∈ Pfull, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ Psmall, (1 : ℝ) / (p : ℝ)) + kappa (oddPrimesIn t z) := by
    rw [hsplit, Finset.sum_union hdisj]; rfl
  have hsmall_le : ∑ p ∈ Psmall, (1 : ℝ) / (p : ℝ) ≤ (max 3 t : ℝ) := by
    calc
      ∑ p ∈ Psmall, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ Psmall, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
        exact div_le_one_of_le₀ hp1 (by positivity)
      _ = (Psmall.card : ℝ) := by simp
      _ ≤ (max 3 t : ℝ) := by
        have hle : Psmall.card ≤ max 3 t := by
          calc Psmall.card ≤ (Finset.Icc 2 (max 3 t - 1)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = (max 3 t - 1) + 1 - 2 := Nat.card_Icc _ _
            _ ≤ max 3 t := by omega
        exact_mod_cast hle
  linarith

/-! ## Section 6: Main Theorems (JSP-000516 / Erdős Problem #635) -/

/-- **Main Theorem 1 (Quantitative rate, Theorem C.4.1 of arXiv:2608.16977):**
For every `t ≥ 1`, there exists `N₀` such that for all `N ≥ N₀`,
`⌈N / 2⌉ ≤ F(N; t) ≤ N / 2 + 3 * N / √(log (log N))`. -/
theorem erdos_635_quantitative (t : ℕ) (ht : 1 ≤ t) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (((N + 1) / 2 : ℕ) : ℝ) ≤ (maxAdmissibleCard N t : ℝ) ∧
      (maxAdmissibleCard N t : ℝ) ≤
        (N : ℝ) / 2 + 3 * (N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ))) := by
  -- Choose M₀ large enough so that:
  -- (1) log (log N) ≥ 2 * (log 3 + 2 + max 3 t) + 2, so κ ≥ (1/2) log (log N) ≥ 1
  -- (2) z = ⌊N^(1/3)⌋ satisfies z ≥ max 3 t and z ≥ 4
  -- (3) √(log (log N)) ≤ N
  have _ : 1 ≤ t := ht
  set C : ℝ := Real.log 3 + 2 + (max 3 t : ℝ)
  -- Take N₀ large enough via Real.exp (Real.exp ...)
  set T : ℝ := max (2 * C + 2) 16
  set N₁ : ℕ := max (Nat.ceil (Real.exp (Real.exp T))) ((max 4 (max 3 t) + 1) ^ 3)
  refine ⟨max N₁ 100, fun N hN => ?_⟩
  refine ⟨by exact_mod_cast lower_bound_odds N t, ?_⟩
  obtain ⟨A, hsub, hadm, hcard⟩ := exists_maxAdmissibleCard N t
  rw [← hcard]
  have hN_ge_N1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN100 : 100 ≤ N := le_trans (le_max_right _ _) hN
  have hN_ge_exp : Real.exp (Real.exp T) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) hN_ge_N1)
  have hlogN_ge : Real.exp T ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at h
  have hloglogN_ge : T ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hlogN_ge
    rwa [Real.log_exp] at h
  have hT_ge16 : (16 : ℝ) ≤ T := le_max_right _ _
  have hT_geC : 2 * C + 2 ≤ T := le_max_left _ _
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  -- Define integer cube root z = ⌊N^(1/3)⌋ using Nat.find
  have hex : ∃ k : ℕ, N < (k + 1) ^ 3 := ⟨N, by
    calc N < N + 1 := Nat.lt_succ_self N
      _ = (N + 1) ^ 1 := (pow_one _).symm
      _ ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)⟩
  set z : ℕ := Nat.find hex with hz_def
  have hz_hi : N < (z + 1) ^ 3 := Nat.find_spec hex
  have hz_lo : z ^ 3 ≤ N := by
    rcases Nat.eq_zero_or_pos z with hz0 | hzpos
    · simp [hz0]
    · have hprev : ¬ (N < (z - 1 + 1) ^ 3) :=
        Nat.find_min hex (show z - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel hzpos] at hprev
      omega
  have hz_ge : max 4 (max 3 t) ≤ z := by
    have hcub : (max 4 (max 3 t) + 1) ^ 3 ≤ N := le_trans (le_max_right _ _) hN_ge_N1
    by_contra hlt
    push Not at hlt
    have : (z + 1) ^ 3 ≤ (max 4 (max 3 t) + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hz_ge_t : max 3 t ≤ z := le_trans (le_max_right _ _) hz_ge
  have hz_ge_4 : 4 ≤ z := le_trans (le_max_left _ _) hz_ge
  set P := oddPrimesIn t z
  -- Lower bound κ = kappa P ≥ (1/2) * log (log N) ≥ 1
  have hlogz1 : Real.log (N : ℝ) / 3 < Real.log ((z : ℝ) + 1) := by
    have h1 : (N : ℝ) < ((z : ℝ) + 1) ^ 3 := by exact_mod_cast hz_hi
    have h2 : Real.log (N : ℝ) < Real.log (((z : ℝ) + 1) ^ 3) :=
      Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2
    norm_num at h2
    linarith
  have hloglogz1 : Real.log (Real.log (N : ℝ)) - Real.log 3 ≤ Real.log (Real.log ((z : ℝ) + 1)) := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (Real.exp_pos T) hlogN_ge
    have h := Real.log_le_log (by positivity : 0 < Real.log (N : ℝ) / 3) (le_of_lt hlogz1)
    rw [Real.log_div (ne_of_gt hlogN_pos) (by norm_num)] at h
    exact h
  have hκ_ge_half : Real.log (Real.log (N : ℝ)) / 2 ≤ kappa P := by
    have h1 := kappa_oddPrimesIn_ge t z hz_ge_t
    have hCdef : C = Real.log 3 + 2 + (max 3 t : ℝ) := rfl
    linarith
  have hκ_ge1 : (1 : ℝ) ≤ kappa P := by linarith
  -- Check 2 * |P|^2 ≤ N * κ / 2
  have hP_small : 2 * (P.card : ℝ) ^ 2 ≤ (N : ℝ) * kappa P / 2 := by
    have hcard_le : (P.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast card_oddPrimesIn_le t z
    have hz4R : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge_4
    have hz3_le : (z : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hz_lo
    have hcard_sq : (P.card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
    have h1 : 4 * (P.card : ℝ) ^ 2 ≤ (z : ℝ) ^ 3 := by
      have hz3 : (z : ℝ) ^ 3 = (z : ℝ) * (z : ℝ) ^ 2 := by ring
      rw [hz3]
      nlinarith [sq_nonneg (z : ℝ)]
    nlinarith
  -- Apply master bound
  have hmaster : (A.card : ℝ) ≤ ((N + 1) / 2 : ℕ) + (N : ℝ) * Real.sqrt (3 / kappa P) :=
    card_le_of_prime_set (by omega) hsub hadm
      (fun p hp => let ⟨h1, h2, h3, _⟩ := oddPrimesIn_spec hp; ⟨h1, h2, h3⟩)
      (by linarith) hP_small
  -- Convert √(3 / κ) ≤ √(6 / log (log N)) and absorb the +1/2 rounding term
  have hceil_le : (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 + 1 / 2 := by
    have h2 : 2 * ((N + 1) / 2) ≤ N + 1 := by omega
    have hR : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hsqrt_le : Real.sqrt (3 / kappa P) ≤ Real.sqrt 6 / Real.sqrt (Real.log (Real.log (N : ℝ))) := by
    have hdiv : 3 / kappa P ≤ 6 / Real.log (Real.log (N : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) hll_pos]
      linarith
    calc
      Real.sqrt (3 / kappa P) ≤ Real.sqrt (6 / Real.log (Real.log (N : ℝ))) :=
        Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt 6 / Real.sqrt (Real.log (Real.log (N : ℝ))) :=
        Real.sqrt_div (by norm_num) _
  have hsqrt6 : Real.sqrt 6 ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hll_le_N : Real.sqrt (Real.log (Real.log (N : ℝ))) ≤ (N : ℝ) := by
    have hlog1 : Real.log (N : ℝ) ≤ (N : ℝ) := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    have hlog2 : Real.log (Real.log (N : ℝ)) ≤ (N : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (lt_of_lt_of_le (Real.exp_pos T) hlogN_ge)) (by linarith)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hhalf_le : (1 : ℝ) / 2 ≤ (1 / 2) * ((N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ)))) := by
    have hspos : 0 < Real.sqrt (Real.log (Real.log (N : ℝ))) := Real.sqrt_pos.mpr hll_pos
    have h1 : (1 : ℝ) ≤ (N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ))) :=
      (one_le_div hspos).mpr hll_le_N
    linarith
  have hN_sqrt_le : (N : ℝ) * Real.sqrt (3 / kappa P) ≤
      (5 / 2) * ((N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ)))) := by
    have h1 : (N : ℝ) * Real.sqrt (3 / kappa P) ≤
        (N : ℝ) * (Real.sqrt 6 / Real.sqrt (Real.log (Real.log (N : ℝ)))) :=
      mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)
    have h2 : (N : ℝ) * (Real.sqrt 6 / Real.sqrt (Real.log (Real.log (N : ℝ)))) =
        Real.sqrt 6 * ((N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ)))) := by ring
    have h3 : 0 ≤ (N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ))) := by positivity
    nlinarith
  have hring : (1 / 2 : ℝ) * ((N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ)))) +
      (5 / 2) * ((N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ)))) =
      3 * (N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ))) := by ring
  linarith

/-- **Main Theorem 2 (Asymptotic `ε-N₀` form matching JSP-000516 / Erdős #635):**
For every `t ≥ 1` and `ε > 0`, there exists `N₀` such that for all `N ≥ N₀` and every
`t`-admissible subset `A ⊆ {1, ..., N}`, `|A| ≤ (1/2 + ε) * N`. -/
theorem erdos_635_asymptotic (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 N → IsAdmissible t A → (A.card : ℝ) ≤ (1 / 2 + ε) * (N : ℝ) := by
  obtain ⟨N₁, hquant⟩ := erdos_635_quantitative t ht
  -- Choose N₂ so that 3 / √(log (log N)) ≤ ε for N ≥ N₂
  set B : ℝ := (3 / ε) ^ 2
  set N₂ : ℕ := max N₁ (max (Nat.ceil (Real.exp (Real.exp (max B 1)))) 10)
  refine ⟨N₂, fun N hN A hsub hadm => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_exp : Real.exp (Real.exp (max B 1)) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hlogN : Real.exp (max B 1) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hN_exp
    rwa [Real.log_exp] at h
  have hloglogN : max B 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hlogN
    rwa [Real.log_exp] at h
  have hB_le : B ≤ Real.log (Real.log (N : ℝ)) := le_trans (le_max_left _ _) hloglogN
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hloglogN)
  have hsqrt_ge : 3 / ε ≤ Real.sqrt (Real.log (Real.log (N : ℝ))) := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hll_pos)]
    exact hB_le
  have h3_div_le : 3 / Real.sqrt (Real.log (Real.log (N : ℝ))) ≤ ε := by
    have hspos : 0 < Real.sqrt (Real.log (Real.log (N : ℝ))) := Real.sqrt_pos.mpr hll_pos
    rw [div_le_iff₀ hspos]
    have hmul := (div_le_iff₀ hε).mp hsqrt_ge
    linarith
  have hcard_le : (A.card : ℝ) ≤ (maxAdmissibleCard N t : ℝ) := by
    exact_mod_cast card_le_maxAdmissibleCard hsub hadm
  have hupper := (hquant N hN1).2
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hterm : 3 * (N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ))) ≤ ε * (N : ℝ) := by
    rw [show 3 * (N : ℝ) / Real.sqrt (Real.log (Real.log (N : ℝ))) =
        (3 / Real.sqrt (Real.log (Real.log (N : ℝ)))) * (N : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right h3_div_le hN_nn
  linarith

/-- **Main Theorem 3 (Limit form):**
For every `t ≥ 1`, `F(N; t) / N → 1 / 2` as `N → ∞`. -/
theorem erdos_635_limit (t : ℕ) (ht : 1 ≤ t) :
    Tendsto (fun N : ℕ => (maxAdmissibleCard N t : ℝ) / (N : ℝ)) atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hbound⟩ := erdos_635_asymptotic t ht (ε / 2) (by linarith)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  obtain ⟨A, hsub, hadm, hcard⟩ := exists_maxAdmissibleCard N t
  have hup : (maxAdmissibleCard N t : ℝ) ≤ (1 / 2 + ε / 2) * (N : ℝ) := by
    rw [← hcard]
    exact hbound N hN0 A hsub hadm
  have hlo : (N : ℝ) / 2 ≤ (maxAdmissibleCard N t : ℝ) := by
    have h1 := lower_bound_odds N t
    have h2 : N ≤ 2 * ((N + 1) / 2) := by omega
    have h2R : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    have h1R : (((N + 1) / 2 : ℕ) : ℝ) ≤ (maxAdmissibleCard N t : ℝ) := by exact_mod_cast h1
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : (1 : ℝ) / 2 ≤ (maxAdmissibleCard N t : ℝ) / (N : ℝ) :=
      (le_div_iff₀ hNpos).mpr (by linarith)
    linarith
  · have : (maxAdmissibleCard N t : ℝ) / (N : ℝ) ≤ 1 / 2 + ε / 2 :=
      (div_le_iff₀ hNpos).mpr hup
    linarith

end JSP516
