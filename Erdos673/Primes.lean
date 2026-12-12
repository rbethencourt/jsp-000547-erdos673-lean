module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset Real

namespace Erdos673

/-- Chebyshev's first function $\theta(N) = \sum_{p \le N} \log p$. -/
noncomputable def theta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)

lemma prime_not_dvd_factorial {p n : ℕ} (hp : p.Prime) (h : n < p) : ¬ p ∣ n.factorial := by
  induction n with
  | zero =>
    simp only [Nat.factorial_zero]
    intro hdvd
    have := Nat.le_of_dvd (by norm_num) hdvd
    have := hp.two_le
    omega
  | succ k ih =>
    rw [Nat.factorial_succ, hp.dvd_mul]
    rintro (h1 | h2)
    · have := Nat.le_of_dvd (by omega) h1
      omega
    · exact ih (by omega) h2

lemma prod_primes_Ioc_dvd_choose (a b : ℕ) (hab : a ≤ b) :
    (∏ p ∈ (Finset.Ioc (max a (b - a)) b).filter Nat.Prime, p) ∣ b.choose a := by
  have hfac : b.choose a * (a.factorial * (b - a).factorial) = b.factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hab
  refine Finset.prod_primes_dvd (b.choose a)
    (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  rcases hp with ⟨⟨hgt, hle⟩, hp⟩
  have ha_lt : a < p := lt_of_le_of_lt (le_max_left _ _) hgt
  have hba_lt : b - a < p := lt_of_le_of_lt (le_max_right _ _) hgt
  have hdvd_b : p ∣ b.factorial := Nat.dvd_factorial hp.pos hle
  have hndvd_a : ¬ p ∣ a.factorial := prime_not_dvd_factorial hp ha_lt
  have hndvd_ba : ¬ p ∣ (b - a).factorial := prime_not_dvd_factorial hp hba_lt
  have hndvd_prod : ¬ p ∣ a.factorial * (b - a).factorial := by
    rw [hp.dvd_mul]; exact not_or.mpr ⟨hndvd_a, hndvd_ba⟩
  rw [← hfac] at hdvd_b
  exact (hp.dvd_mul.mp hdvd_b).resolve_right hndvd_prod

lemma sum_log_primes_Ioc_le_log_choose (a b : ℕ) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ioc (max a (b - a)) b).filter Nat.Prime, Real.log (p : ℝ) ≤
      Real.log (b.choose a : ℝ) := by
  set S := (Finset.Ioc (max a (b - a)) b).filter Nat.Prime
  have hprod_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hchoose_pos : 0 < b.choose a := Nat.choose_pos hab
  have hdvd := prod_primes_Ioc_dvd_choose a b hab
  have hle : (∏ p ∈ S, p : ℕ) ≤ b.choose a := Nat.le_of_dvd hchoose_pos hdvd
  have hlog_prod : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [hlog_prod]
  exact Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hle)

lemma choose_two_mul_le (m : ℕ) : (2 * m).choose m ≤ 4 ^ m := by
  have hsum : (2 * m).choose m ≤ ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at hsum
  calc (2 * m).choose m ≤ 2 ^ (2 * m) := hsum
    _ = (2 ^ 2) ^ m := by rw [pow_mul]
    _ = 4 ^ m := by norm_num

lemma choose_two_mul_add_one_le (m : ℕ) : (2 * m + 1).choose m ≤ 4 ^ m := by
  have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    have h := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rwa [hsub] at h
  have hpair : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have hsum : ∑ i ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose i ≤
      ∑ i ∈ Finset.range (2 * m + 2), (2 * m + 1).choose i :=
    Finset.sum_le_sum_of_subset hpair
  rw [Finset.sum_pair (by omega : m ≠ m + 1), hsym, Nat.sum_range_choose] at hsum
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul]; norm_num; ring
  omega

lemma theta_split {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    theta b = theta a + ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold theta
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint ((Finset.Icc 1 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2
    omega
  rw [hunion, Finset.filter_union, Finset.sum_union hdisj]

/-- Chebyshev's upper bound: $\theta(N) = \sum_{p \le N} \log p \le (4 \log 2) N$. -/
lemma theta_le (N : ℕ) : theta N ≤ (4 * Real.log 2) * N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hN1 : N ≤ 1
    · have hth : theta N = 0 := by
        unfold theta
        apply Finset.sum_eq_zero
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Icc] at hp
        have := hp.2.two_le
        omega
      rw [hth]
      positivity
    · push Not at hN1
      by_cases heven : N % 2 = 0
      · set m := N / 2
        have hN : N = 2 * m := by omega
        have hm1 : 1 ≤ m := by omega
        have hm_lt : m < N := by omega
        rw [hN, theta_split hm1 (by omega : m ≤ 2 * m)]
        have hih := ih m hm_lt
        have hseg := sum_log_primes_Ioc_le_log_choose m (2 * m) (by omega)
        have hmax : max m (2 * m - m) = m := by omega
        rw [hmax] at hseg
        have hch : Real.log ((2 * m).choose m : ℝ) ≤ (2 * Real.log 2) * m := by
          have hle : ((2 * m).choose m : ℝ) ≤ (4 : ℝ) ^ m := by
            exact_mod_cast choose_two_mul_le m
          have hpos : (0 : ℝ) < ((2 * m).choose m : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
          calc Real.log ((2 * m).choose m : ℝ)
              ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log hpos hle
            _ = m * Real.log 4 := Real.log_pow 4 m
            _ = m * Real.log ((2 : ℝ) ^ 2) := by norm_num
            _ = (2 * Real.log 2) * m := by rw [Real.log_pow]; push_cast; ring
        have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        rw [hcast]
        nlinarith
      · set m := N / 2
        have hN : N = 2 * m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        have hm1_lt : m + 1 < N := by omega
        rw [hN, theta_split (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1)]
        have hih := ih (m + 1) hm1_lt
        have hseg := sum_log_primes_Ioc_le_log_choose m (2 * m + 1) (by omega)
        have hmax : max m (2 * m + 1 - m) = m + 1 := by omega
        rw [hmax] at hseg
        have hch : Real.log ((2 * m + 1).choose m : ℝ) ≤ (2 * Real.log 2) * m := by
          have hle : ((2 * m + 1).choose m : ℝ) ≤ (4 : ℝ) ^ m := by
            exact_mod_cast choose_two_mul_add_one_le m
          have hpos : (0 : ℝ) < ((2 * m + 1).choose m : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m + 1)
          calc Real.log ((2 * m + 1).choose m : ℝ)
              ≤ Real.log ((4 : ℝ) ^ m) := Real.log_le_log hpos hle
            _ = m * Real.log 4 := Real.log_pow 4 m
            _ = m * Real.log ((2 : ℝ) ^ 2) := by norm_num
            _ = (2 * Real.log 2) * m := by rw [Real.log_pow]; push_cast; ring
        have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        have hcast2 : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
        rw [hcast1] at hih
        rw [hcast2]
        nlinarith

lemma sum_log_prime_divisors_le_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ m.divisors.filter Nat.Prime, Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
  set S := m.divisors.filter Nat.Prime
  have hprod_dvd : (∏ p ∈ S, p) ∣ m := by
    refine Finset.prod_primes_dvd m
      (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
    intro p hp
    exact Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hp).1
  have hprod_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hle : (∏ p ∈ S, p) ≤ m := Nat.le_of_dvd (by omega) hprod_dvd
  have hlog_prod : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [hlog_prod]
  exact Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hle)

/-- Mertens' first theorem upper bound:
$\sum_{p \le N} \frac{\log p}{p} \le \log N + 4 \log 2$ for all $N \ge 1$. -/
lemma sum_log_div_prime_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      Real.log (N : ℝ) + 4 * Real.log 2 := by
  set P := (Finset.Icc 1 N).filter Nat.Prime
  -- Double counting: ∑_{p ∈ P} ⌊N/p⌋ log p = ∑_{m ∈ Icc 1 N} ∑_{p ∣ m, p prime} log p ≤ N log N
  have hdouble :
      ∑ p ∈ P, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ m.divisors.filter Nat.Prime, Real.log (p : ℝ) := by
    have hcard : ∀ p ∈ P, ((Finset.Icc 1 N).filter (p ∣ ·)).card = N / p := by
      intro p hp
      have hp_pos : 0 < p := (Finset.mem_filter.mp hp).2.pos
      have hbij : (Finset.Icc 1 N).filter (p ∣ ·) = (Finset.Icc 1 (N / p)).image (p * ·) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
          refine ⟨k, ⟨?_, ?_⟩, rfl⟩
          · by_contra hk0
            have hk : k = 0 := by omega
            subst hk; omega
          · exact (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith)
        · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, dvd_mul_right p k⟩
          · exact Nat.mul_pos hp_pos (by omega)
          · exact (Nat.le_div_iff_mul_le hp_pos).mp hkN |> fun h => by linarith
      rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hp_pos.ne')]
      simp
    calc ∑ p ∈ P, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ)
        = ∑ p ∈ P, ∑ _m ∈ (Finset.Icc 1 N).filter (p ∣ ·), Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_const, nsmul_eq_mul, hcard p hp]
      _ = ∑ p ∈ P, ∑ m ∈ Finset.Icc 1 N, if p ∣ m then Real.log (p : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ P, if p ∣ m then Real.log (p : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ m.divisors.filter Nat.Prime, Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext p
          simp only [P, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨⟨_, _⟩, hp⟩, hpm⟩
            exact ⟨⟨hpm, by omega⟩, hp⟩
          · rintro ⟨⟨hpm, _⟩, hp⟩
            exact ⟨⟨⟨hp.pos, (Nat.le_of_dvd (by omega) hpm).trans hm.2⟩, hp⟩, hpm⟩
  have hupper : ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ m.divisors.filter Nat.Prime, Real.log (p : ℝ) ≤
      (N : ℝ) * Real.log (N : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ m.divisors.filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) := by
          refine Finset.sum_le_sum fun m hm => sum_log_prime_divisors_le_log (Finset.mem_Icc.mp hm).1
      _ ≤ ∑ _m ∈ Finset.Icc 1 N, Real.log (N : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm.2)
      _ = (N : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
  have hlower : (N : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) - theta N ≤
      ∑ p ∈ P, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    unfold theta
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    have hdiv_ge : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have hmod : N < (N / p + 1) * p := by
        have := Nat.div_add_mod N p
        have := Nat.mod_lt N hp_prime.pos
        nlinarith
      have hmod' : (N : ℝ) < (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hmod
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_ge hlog_nonneg
    calc (N : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
        = ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
      _ ≤ ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := hmul
  have hth := theta_le N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcomb : (N : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤
      (N : ℝ) * (Real.log (N : ℝ) + 4 * Real.log 2) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hN_pos

/-- Mertens' second theorem upper bound:
$\sum_{p \le N} \frac{1}{p} \le \log(\log N) + 8$ for all $N \ge 3$. -/
lemma sum_inv_prime_le {N : ℕ} (hN : 3 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (N : ℝ)) + 8 := by
  let A : ℕ → ℝ := fun k =>
    ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  have hA_diff : ∀ k : ℕ, 2 ≤ k →
      A k - A (k - 1) = if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    simp only [A, hIcc, Finset.filter_insert]
    split_ifs with hkp
    · rw [Finset.sum_insert]
      · ring
      · simp [hnotmem]
    · ring
  have hsplit2 :
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (1 : ℝ) / 2 + ∑ k ∈ Finset.Icc 3 N, (A k - A (k - 1)) / Real.log (k : ℝ) := by
    have h1 : Finset.Icc 1 N = insert 1 (insert 2 (Finset.Icc 3 N)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2not : (2 : ℕ) ∉ (Finset.Icc 3 N).filter Nat.Prime := by simp
    rw [h1, Finset.filter_insert]
    simp only [Nat.not_prime_one, ↓reduceIte]
    rw [Finset.filter_insert]
    simp only [Nat.prime_two, ↓reduceIte]
    rw [Finset.sum_insert h2not]
    norm_num
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [hA_diff k (by omega)]
    split_ifs with hkp
    · have hlog_pos : (0 : ℝ) < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      field_simp [hlog_pos.ne']
    · simp
  -- Discrete summation by parts on k ∈ Icc 3 N
  have hsbp : ∀ M : ℕ, 3 ≤ M →
      ∑ k ∈ Finset.Icc 3 M, (A k - A (k - 1)) / Real.log (k : ℝ) =
      A M / Real.log (M : ℝ) - A 2 / Real.log (3 : ℝ) +
      ∑ k ∈ Finset.Ico 3 M, A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm3 : m < 3
      · have hm : m = 2 := by omega
        subst hm
        simp
        ring
      · push Not at hm3
        have hIcc_succ : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIco_succ : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIcc_succ, Finset.sum_insert (by simp), ih hm3,
          hIco_succ, Finset.sum_insert (by simp)]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        ring
  -- Bound each term of the Abel sum using A k ≤ log k + 4 log 2 and 1 - x ≤ -log x
  have hterm : ∀ k ∈ Finset.Ico 3 N,
      A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
      (4 * Real.log 2) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hlk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))
    have hdiff_nonneg : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hlk hlk_le
    have hAk : A k ≤ Real.log (k : ℝ) + 4 * Real.log 2 := sum_log_div_prime_le (by omega)
    have hstep1 : A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        (Real.log (k : ℝ) + 4 * Real.log 2) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hAk hdiff_nonneg
    have hlog_ineq : 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) ≤
        Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hlk hlk1)
      rw [Real.log_div hlk.ne' hlk1.ne'] at h
      linarith
    have hmul_eq : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
      field_simp [hlk.ne', hlk1.ne']
    linarith [hstep1, hlog_ineq, hmul_eq]
  -- Telescope both sums over Ico 3 N
  have htele : ∀ (f : ℕ → ℝ) (M : ℕ), 3 ≤ M →
      ∑ k ∈ Finset.Ico 3 M, (f (k + 1) - f k) = f M - f 3 := by
    intro f M hM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm3 : m < 3
      · have hm : m = 2 := by omega
        subst hm; simp
      · push Not at hm3
        have hIco_succ : Finset.Ico 3 (m + 1) = insert m (Finset.Ico 3 m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco_succ, Finset.sum_insert (by simp), ih hm3]
        ring
  have hsum_le :
      ∑ k ∈ Finset.Ico 3 N, A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (3 : ℝ))) +
      (4 * Real.log 2) * (1 / Real.log (3 : ℝ) - 1 / Real.log (N : ℝ)) := by
    calc ∑ k ∈ Finset.Ico 3 N, A k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Ico 3 N,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            (4 * Real.log 2) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Ico 3 N,
            (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)))) +
          (4 * Real.log 2) * ∑ k ∈ Finset.Ico 3 N,
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (Real.log (Real.log (N : ℝ)) - Real.log (Real.log (3 : ℝ))) +
          (4 * Real.log 2) * (1 / Real.log (3 : ℝ) - 1 / Real.log (N : ℝ)) := by
          have ht1 := htele (fun k => Real.log (Real.log (k : ℝ))) N hN
          have ht2 := htele (fun k => -(1 / Real.log (k : ℝ))) N hN
          have ht2' : ∑ k ∈ Finset.Ico 3 N,
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
              1 / Real.log (3 : ℝ) - 1 / Real.log (N : ℝ) := by
            have : ∀ k : ℕ, 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) =
                -(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log (k : ℝ)) := fun k => by ring
            simp_rw [this]
            rw [ht2]
            norm_num
            ring
          rw [ht1, ht2']
          norm_num
  have hlog3_gt_one : (1 : ℝ) < Real.log (3 : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlog2_lt_one : Real.log (2 : ℝ) < 1 := by
    have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have := Real.log_lt_log (by norm_num) h1
    rwa [Real.log_exp] at this
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hAN : A N / Real.log (N : ℝ) ≤ 1 + (4 * Real.log 2) / Real.log (N : ℝ) := by
    have hle := sum_log_div_prime_le (by omega : 1 ≤ N)
    rw [div_le_iff₀ hlogN_pos]
    have : (1 + 4 * Real.log 2 / Real.log (N : ℝ)) * Real.log (N : ℝ) =
        Real.log (N : ℝ) + 4 * Real.log 2 := by field_simp [hlogN_pos.ne']
    linarith
  have hA2_nonneg : 0 ≤ A 2 := Finset.sum_nonneg fun p hp => by
    have hp' := (Finset.mem_filter.mp hp).2
    have h1 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    positivity
  have hA2_div : 0 ≤ A 2 / Real.log (3 : ℝ) := div_nonneg hA2_nonneg (by linarith)
  have hll3_nonneg : 0 ≤ Real.log (Real.log (3 : ℝ)) := Real.log_nonneg hlog3_gt_one.le
  have h4div3 : (4 * Real.log 2) * (1 / Real.log (3 : ℝ)) ≤ 4 := by
    have h1 : 1 / Real.log (3 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  rw [hsplit2, hsbp N hN]
  have hcancel : (4 * Real.log 2) * (1 / Real.log (3 : ℝ) - 1 / Real.log (N : ℝ)) =
      (4 * Real.log 2) * (1 / Real.log (3 : ℝ)) - (4 * Real.log 2) / Real.log (N : ℝ) := by ring
  linarith [hsum_le, hAN, hA2_div, hll3_nonneg, h4div3, hcancel]

/-- Harmonic sum lower bound: $\log(N + 1) \le \sum_{n=1}^N \frac{1}{n}$. -/
lemma log_le_harmonic (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        1 / ((m + 1 : ℕ) : ℝ) := by
      have hdiv : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 + 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [← Real.log_div (by positivity) hm1_pos.ne', hdiv]
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((m + 1 : ℕ) : ℝ))
      linarith
    linarith

/-- Harmonic sum upper bound: $\sum_{n=1}^N \frac{1}{n} \le 1 + \log N$ for $N \ge 1$. -/
lemma harmonic_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h
        have hsub : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm1]

end Erdos673
