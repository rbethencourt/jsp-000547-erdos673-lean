module

public import Erdos673.Primes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic

@[expose] public section

open Finset Real

namespace Erdos673

/-- Submultiplicativity of the divisor counting function: $\tau(ab) \le \tau(a)\tau(b)$. -/
lemma divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases hd with ⟨hdab, hab0⟩
    rw [Finset.mem_image]
    set g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hgd : g ∣ d := Nat.gcd_dvd_left d a
    have hga : g ∣ a := Nat.gcd_dvd_right d a
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hd2_dvd : d / g ∣ b := by
      have hmul : g * (d / g) ∣ g * ((a / g) * b) := by
        rw [Nat.mul_div_cancel' hgd, ← mul_assoc, Nat.mul_div_cancel' hga]
        exact hdab
      have hdiv : d / g ∣ (a / g) * b := (Nat.mul_dvd_mul_iff_left hg_pos).mp hmul
      exact hcop.dvd_of_dvd_mul_left hdiv
    refine ⟨(g, d / g), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hga, ha⟩,
      Nat.mem_divisors.mpr ⟨hd2_dvd, hb⟩⟩, Nat.mul_div_cancel' hgd⟩
  calc (a * b).divisors.card
      ≤ ((a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = a.divisors.card * b.divisors.card := Finset.card_product _ _

lemma sqrt_divisors_mul_le (a b : ℕ) :
    Real.sqrt ((a * b).divisors.card : ℝ) ≤
      Real.sqrt (a.divisors.card : ℝ) * Real.sqrt (b.divisors.card : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (by exact_mod_cast divisors_card_mul_le a b)

lemma divisors_card_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).divisors.card = a + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

/-- The finite set of positive integers whose prime factors all lie in `P` and
whose prime-power exponents are all at most `E`. -/
noncomputable def smoothSet (P : Finset ℕ) (E : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (∏ p ∈ P, p ^ E)).filter fun n =>
    (∀ p, p.Prime → p ∣ n → p ∈ P) ∧ ∀ p ∈ P, n.factorization p ≤ E

lemma mem_smoothSet_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {E n : ℕ} :
    n ∈ smoothSet P E ↔
      0 < n ∧ (∀ p, p.Prime → p ∣ n → p ∈ P) ∧ ∀ p ∈ P, n.factorization p ≤ E := by
  unfold smoothSet
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn1, _⟩, h1, h2⟩
    exact ⟨by omega, h1, h2⟩
  · rintro ⟨hn0, h1, h2⟩
    refine ⟨⟨by omega, ?_⟩, h1, h2⟩
    have hfac := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsupp : n.factorization.support ⊆ P := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      exact h1 p hp.1 hp.2.1
    have hprod_le : ∏ p ∈ n.factorization.support, p ^ (n.factorization p) ≤ ∏ p ∈ P, p ^ E := by
      calc ∏ p ∈ n.factorization.support, p ^ (n.factorization p)
          ≤ ∏ p ∈ P, p ^ (n.factorization p) := by
            refine Finset.prod_le_prod_of_subset_of_one_le hsupp fun p hp _ => ?_
            exact Nat.one_le_pow _ _ (hP p hp).pos
        _ ≤ ∏ p ∈ P, p ^ E := by
            refine Finset.prod_le_prod fun p hp => ?_
            exact Nat.pow_le_pow_right (hP p hp).pos (h2 p hp)
    have hfac' : ∏ p ∈ n.factorization.support, p ^ (n.factorization p) = n := by
      simpa [Finsupp.prod] using hfac
    omega

/-- General finite Euler-product upper bound for nonneg submultiplicative functions. -/
lemma euler_product_le (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg1 : g 1 = 1)
    (hgmul : ∀ a b, g (a * b) ≤ g a * g b) (E : ℕ) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∑ n ∈ smoothSet P E, g n / (n : ℝ) ≤
        ∏ p ∈ P, ∑ a ∈ Finset.range (E + 1), g (p ^ a) / ((p ^ a : ℕ) : ℝ) := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _
    have hS : smoothSet ∅ E = {1} := by
      ext n
      rw [mem_smoothSet_iff (by simp), Finset.mem_singleton]
      constructor
      · rintro ⟨hn0, h1, _⟩
        by_contra hne
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne
        exact absurd (h1 p hp hpn) (Finset.notMem_empty p)
      · rintro rfl
        refine ⟨by omega, ?_, by simp⟩
        intro p hp h1
        have := Nat.le_of_dvd (by norm_num) h1
        have := hp.two_le
        omega
    rw [hS, Finset.sum_singleton, Finset.prod_empty, hg1, Nat.cast_one, div_one]
  | @insert p P hp_not ih =>
    intro hP_all
    have hp : p.Prime := hP_all p (Finset.mem_insert_self p P)
    have hP : ∀ q ∈ P, q.Prime := fun q hq => hP_all q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_not]
    -- Every n ∈ smoothSet (insert p P) E factors as p^a * m with a ≤ E and m ∈ smoothSet P E
    have hsub : smoothSet (insert p P) E ⊆
        (Finset.range (E + 1) ×ˢ smoothSet P E).image (fun am => p ^ am.1 * am.2) := by
      intro n hn
      rw [mem_smoothSet_iff hP_all] at hn
      rcases hn with ⟨hn0, hsupp, hexp⟩
      set a := n.factorization p
      set m := n / p ^ a
      have ha_le : a ≤ E := hexp p (Finset.mem_insert_self p P)
      have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
      have hnm : p ^ a * m = n := Nat.mul_div_cancel' hpa_dvd
      have hm0 : 0 < m := by
        by_contra hm
        have hm' : m = 0 := Nat.eq_zero_of_not_pos hm
        rw [hm', mul_zero] at hnm
        exact hn0.ne' hnm.symm
      have hp_ndvd_m : ¬ p ∣ m := by
        intro hpm
        have hpa1 : p ^ (a + 1) ∣ n := by
          rw [pow_succ, ← hnm]
          exact Nat.mul_dvd_mul_left (p ^ a) hpm
        have hle := (hp.pow_dvd_iff_le_factorization hn0.ne').mp hpa1
        omega
      have hm_mem : m ∈ smoothSet P E := by
        rw [mem_smoothSet_iff hP]
        refine ⟨hm0, ?_, ?_⟩
        · intro q hq hqm
          have hqn : q ∣ n := hqm.trans ⟨p ^ a, by rw [mul_comm, hnm]⟩
          have hq_in := hsupp q hq hqn
          rw [Finset.mem_insert] at hq_in
          rcases hq_in with rfl | hqP
          · exact absurd hqm hp_ndvd_m
          · exact hqP
        · intro q hq
          have hq_le : m.factorization q ≤ n.factorization q := by
            have hmd : m ∣ n := ⟨p ^ a, by rw [mul_comm, hnm]⟩
            exact (Nat.factorization_le_iff_dvd hm0.ne' hn0.ne').mpr hmd q
          exact hq_le.trans (hexp q (Finset.mem_insert_of_mem hq))
      rw [Finset.mem_image]
      exact ⟨(a, m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hm_mem⟩, hnm⟩
    have hnonneg : ∀ x, 0 ≤ g x / (x : ℝ) := fun x => div_nonneg (hg0 x) (Nat.cast_nonneg x)
    calc ∑ n ∈ smoothSet (insert p P) E, g n / (n : ℝ)
        ≤ ∑ n ∈ (Finset.range (E + 1) ×ˢ smoothSet P E).image (fun am => p ^ am.1 * am.2),
            g n / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hnonneg x
      _ ≤ ∑ am ∈ Finset.range (E + 1) ×ˢ smoothSet P E,
            g (p ^ am.1 * am.2) / ((p ^ am.1 * am.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun x _ => hnonneg _
      _ ≤ ∑ am ∈ Finset.range (E + 1) ×ˢ smoothSet P E,
            (g (p ^ am.1) / ((p ^ am.1 : ℕ) : ℝ)) * (g am.2 / (am.2 : ℝ)) := by
          refine Finset.sum_le_sum fun am _ => ?_
          rw [Nat.cast_mul, div_mul_div_comm]
          exact div_le_div_of_nonneg_right (hgmul _ _) (by positivity)
      _ = (∑ a ∈ Finset.range (E + 1), g (p ^ a) / ((p ^ a : ℕ) : ℝ)) *
          (∑ m ∈ smoothSet P E, g m / (m : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (∑ a ∈ Finset.range (E + 1), g (p ^ a) / ((p ^ a : ℕ) : ℝ)) *
          (∏ q ∈ P, ∑ a ∈ Finset.range (E + 1), g (q ^ a) / ((q ^ a : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (ih hP) ?_
          exact Finset.sum_nonneg fun a _ => div_nonneg (hg0 _) (Nat.cast_nonneg _)

lemma Icc_subset_smoothSet (N : ℕ) :
    Finset.Icc 1 N ⊆ smoothSet ((Finset.Icc 1 N).filter Nat.Prime) N := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  rw [mem_smoothSet_iff (fun p hp => (Finset.mem_filter.mp hp).2)]
  refine ⟨by omega, ?_, ?_⟩
  · intro p hp hpn
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.pos, (Nat.le_of_dvd (by omega) hpn).trans hn.2⟩, hp⟩
  · intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hpow : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    have h2 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
    have h2p : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
      Nat.pow_le_pow_left hp'.two_le _
    omega

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga ih' hfs (hfa.trans hfga)

/-- Divergence of $\sum_p \frac{1}{p}$: for every $B \in \mathbb{R}$, there is a finite set of primes
whose reciprocal sum exceeds $B$. -/
lemma exists_finset_primes_sum_inv_gt (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ B < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
  -- Pick N so that log(N+1) > exp(2 * max B 0)
  set M := Nat.ceil (Real.exp (Real.exp (2 * max B 0 + 1))) + 2
  set P := (Finset.Icc 1 M).filter Nat.Prime
  refine ⟨P, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  have h1 : Real.log ((M + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) :=
    log_le_harmonic M
  have h2 : ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤
      ∑ n ∈ smoothSet P M, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_smoothSet M) fun _ _ _ => by positivity
  have h3 := euler_product_le (fun _ => (1 : ℝ)) (fun _ => by norm_num) rfl
    (fun _ _ => by norm_num) M P (fun p hp => (Finset.mem_filter.mp hp).2)
  have h4 : ∏ p ∈ P, ∑ a ∈ Finset.range (M + 1), (1 : ℝ) / ((p ^ a : ℕ) : ℝ) ≤
      ∏ p ∈ P, Real.exp (2 / (p : ℝ)) := by
    refine prod_le_prod_real P _ _ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
    have hgeom : ∑ a ∈ Finset.range (M + 1), (1 : ℝ) / ((p ^ a : ℕ) : ℝ) ≤ 1 + 2 / (p : ℝ) := by
      have hrew : ∀ a : ℕ, (1 : ℝ) / ((p ^ a : ℕ) : ℝ) = ((p : ℝ)⁻¹) ^ a := fun a => by
        rw [Nat.cast_pow, one_div, inv_pow]
      simp_rw [hrew]
      rw [geom_sum_eq (by have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith)]
      have hden : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith
      have hnum : ((p : ℝ)⁻¹) ^ (M + 1) - 1 ≤ 0 := by
        have : ((p : ℝ)⁻¹) ^ (M + 1) ≤ 1 := pow_le_one₀ (by positivity)
          (inv_le_one_of_one_le₀ (by linarith))
        linarith
      have hfrac : (((p : ℝ)⁻¹) ^ (M + 1) - 1) / ((p : ℝ)⁻¹ - 1) ≤ 1 / (1 - (p : ℝ)⁻¹) := by
        rw [show (((p : ℝ)⁻¹) ^ (M + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
            (1 - ((p : ℝ)⁻¹) ^ (M + 1)) / (1 - (p : ℝ)⁻¹) by
              have : (p : ℝ)⁻¹ - 1 = -(1 - (p : ℝ)⁻¹) := by ring
              rw [this, div_neg]; ring]
        apply div_le_div_of_nonneg_right _ hden.le
        have : 0 ≤ ((p : ℝ)⁻¹) ^ (M + 1) := by positivity
        linarith
      have hinv_le : 1 / (1 - (p : ℝ)⁻¹) ≤ 1 + 2 / (p : ℝ) := by
        rw [div_le_iff₀ hden]
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        have : (1 + 2 / (p : ℝ)) * (1 - (p : ℝ)⁻¹) = 1 + ((p : ℝ) - 2) / ((p : ℝ) ^ 2) := by
          field_simp [hp_ne]; ring
        rw [this]
        have : 0 ≤ ((p : ℝ) - 2) / ((p : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
        linarith
      linarith
    exact hgeom.trans (by linarith [Real.add_one_le_exp (2 / (p : ℝ))])
  rw [← Real.exp_sum] at h4
  have h5 : Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.exp (∑ p ∈ P, 2 / (p : ℝ)) := by linarith
  have hM_gt : Real.exp (Real.exp (2 * max B 0 + 1)) < ((M + 1 : ℕ) : ℝ) := by
    have hceil : Real.exp (Real.exp (2 * max B 0 + 1)) ≤
        (Nat.ceil (Real.exp (Real.exp (2 * max B 0 + 1))) : ℝ) := Nat.le_ceil _
    have hM_cast : ((M + 1 : ℕ) : ℝ) =
        (Nat.ceil (Real.exp (Real.exp (2 * max B 0 + 1))) : ℝ) + 3 := by
      have hM_def : M = Nat.ceil (Real.exp (Real.exp (2 * max B 0 + 1))) + 2 := rfl
      rw [hM_def]; push_cast; ring
    linarith
  have hlogM : Real.exp (2 * max B 0 + 1) < Real.log ((M + 1 : ℕ) : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos _) hM_gt
    rwa [Real.log_exp] at this
  have hexp_lt : Real.exp (2 * max B 0 + 1) < Real.exp (∑ p ∈ P, 2 / (p : ℝ)) :=
    lt_of_lt_of_le hlogM h5
  have hsum_gt : 2 * max B 0 + 1 < ∑ p ∈ P, 2 / (p : ℝ) := Real.exp_lt_exp.mp hexp_lt
  have h2mul : ∑ p ∈ P, 2 / (p : ℝ) = 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [h2mul] at hsum_gt
  linarith [le_max_left B 0]

/-- Tail bound for the prime-power sum of $\sqrt{a+1} / p^a$:
for every prime $p \ge 2$ and every $E$,
$\sum_{a=0}^E \frac{\sqrt{a+1}}{p^a} \le 1 + \frac{\sqrt{2}}{p} + \frac{6}{p^2}$. -/
lemma prime_pow_sqrt_sum_le {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ a ∈ Finset.range (E + 1), Real.sqrt (((p ^ a).divisors.card : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) ≤
      1 + Real.sqrt 2 / (p : ℝ) + 6 / ((p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  -- Rewrite divisor counts
  have hterm : ∀ a : ℕ,
      Real.sqrt (((p ^ a).divisors.card : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) =
      Real.sqrt ((a + 1 : ℕ) : ℝ) / ((p : ℝ) ^ a) := fun a => by
    rw [divisors_card_prime_pow hp a, Nat.cast_pow]
  simp_rw [hterm]
  cases E with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, div_one, Nat.cast_one, Real.sqrt_one]
    have : 0 ≤ Real.sqrt 2 / (p : ℝ) + 6 / ((p : ℝ) ^ 2) := by positivity
    linarith
  | succ E' =>
    -- Split off a = 0 and a = 1
    rw [Finset.sum_range_succ']
    simp only [pow_zero, div_one, Nat.cast_one, Real.sqrt_one, zero_add]
    rw [Finset.sum_range_succ']
    simp only [pow_one, Nat.cast_add, Nat.cast_one, zero_add]
    norm_num
    -- Remaining sum is over k ∈ range E', with a = k + 2
    -- Bound √(k + 3) ≤ k + 2 ≤ 2 * (3/2)^k? Even simpler: √(k + 3) ≤ (3/2)^(k + 1) * 2
    -- Wait: for all k : ℕ, √(k + 3) ≤ 2 * (3/2)^k! Check: k=0: √3 ≤ 2; k=1: √4=2 ≤ 3; k=2: √5 ≤ 4.5!
    -- Even simpler: (k + 3 : ℝ) ≤ 4 * (3/2 : ℝ)^(2*k) = 4 * (9/4)^k!
    have hpow_le : ∀ k : ℕ, Real.sqrt ((k + 2 + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k := by
      intro k
      have hsq : ((k + 2 + 1 : ℕ) : ℝ) ≤ (2 * (3 / 2 : ℝ) ^ k) ^ 2 := by
        induction k with
        | zero => norm_num
        | succ m ihm =>
          have h1 : (2 * (3 / 2 : ℝ) ^ (m + 1)) ^ 2 = (9 / 4 : ℝ) * (2 * (3 / 2 : ℝ) ^ m) ^ 2 := by
            rw [pow_succ]; ring
          rw [h1]
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hcast : ((m + 1 + 2 + 1 : ℕ) : ℝ) = ((m + 2 + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          have hcast2 : ((m + 2 + 1 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
          rw [hcast]
          nlinarith
      calc Real.sqrt ((k + 2 + 1 : ℕ) : ℝ)
          ≤ Real.sqrt ((2 * (3 / 2 : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * (3 / 2 : ℝ) ^ k := Real.sqrt_sq (by positivity)
    have htail : ∑ k ∈ Finset.range E',
        Real.sqrt (((k + 1 + 1 : ℕ) + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (k + 1 + 1)) ≤
        6 / ((p : ℝ) ^ 2) := by
      -- Since p ≥ 2, (3/2) / p ≤ 3/4, so ∑ (3/2)^k / p^k ≤ 1 / (1 - 3/4) = 4;
      -- actually for p ≥ 2: (3/2)/p ≤ 3/4 gives 2 * 4 / p^2 = 8/p^2.
      -- Use (4/3)^k instead! Check: √(k+3) ≤ 2 * (4/3)^k? k=0: √3 ≤ 2; k=1: 2 ≤ 8/3; k=2: √5 ≤ 32/9!
      -- Wait: 2 / (1 - (4/3)/2) = 2 / (1/3) = 6!! EXACTLY 6/p^2!!
      have hpow43 : ∀ k : ℕ, Real.sqrt ((k + 2 + 1 : ℕ) : ℝ) ≤ 2 * (4 / 3 : ℝ) ^ k := by
        intro k
        have hsq : ((k + 2 + 1 : ℕ) : ℝ) ≤ (2 * (4 / 3 : ℝ) ^ k) ^ 2 := by
          induction k with
          | zero => norm_num
          | succ m ihm =>
            have h1 : (2 * (4 / 3 : ℝ) ^ (m + 1)) ^ 2 = (16 / 9 : ℝ) * (2 * (4 / 3 : ℝ) ^ m) ^ 2 := by
              rw [pow_succ]; ring
            rw [h1]
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hcast : ((m + 1 + 2 + 1 : ℕ) : ℝ) = ((m + 2 + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            have hcast2 : ((m + 2 + 1 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
            rw [hcast]
            nlinarith
        calc Real.sqrt ((k + 2 + 1 : ℕ) : ℝ)
            ≤ Real.sqrt ((2 * (4 / 3 : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * (4 / 3 : ℝ) ^ k := Real.sqrt_sq (by positivity)
      calc ∑ k ∈ Finset.range E',
            Real.sqrt (((k + 1 + 1 : ℕ) + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (k + 1 + 1))
          ≤ ∑ k ∈ Finset.range E', (2 / ((p : ℝ) ^ 2)) * ((2 / 3 : ℝ) ^ k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hle := hpow43 k
            have hpow_p : (p : ℝ) ^ (k + 1 + 1) = (p : ℝ) ^ 2 * (p : ℝ) ^ k := by
              rw [show k + 1 + 1 = 2 + k by omega, pow_add]
            rw [hpow_p]
            have hr : (4 / 3 : ℝ) / (p : ℝ) ≤ 2 / 3 := by
              rw [div_le_iff₀ hp_pos]; linarith
            have hrk : ((4 / 3 : ℝ) / (p : ℝ)) ^ k ≤ (2 / 3 : ℝ) ^ k :=
              pow_le_pow_left₀ (by positivity) hr k
            rw [div_pow] at hrk
            calc Real.sqrt (((k + 1 + 1 : ℕ) + 1 : ℕ) : ℝ) / ((p : ℝ) ^ 2 * (p : ℝ) ^ k)
                ≤ (2 * (4 / 3 : ℝ) ^ k) / ((p : ℝ) ^ 2 * (p : ℝ) ^ k) :=
                  div_le_div_of_nonneg_right (by convert hle using 2) (by positivity)
              _ = (2 / ((p : ℝ) ^ 2)) * ((4 / 3 : ℝ) ^ k / (p : ℝ) ^ k) := by ring
              _ ≤ (2 / ((p : ℝ) ^ 2)) * ((2 / 3 : ℝ) ^ k) :=
                  mul_le_mul_of_nonneg_left hrk (by positivity)
        _ = (2 / ((p : ℝ) ^ 2)) * ∑ k ∈ Finset.range E', (2 / 3 : ℝ) ^ k := by
            rw [Finset.mul_sum]
        _ ≤ (2 / ((p : ℝ) ^ 2)) * 3 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
            have hpow0 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ E' := by positivity
            have heq : ((2 / 3 : ℝ) ^ E' - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ E') := by ring
            linarith
        _ = 6 / ((p : ℝ) ^ 2) := by ring
    have hconv : ∑ k ∈ Finset.range E',
        Real.sqrt ((k : ℝ) + 1 + 1 + 1) / ((p : ℝ) ^ (k + 1 + 1)) =
        ∑ k ∈ Finset.range E',
        Real.sqrt (((k + 1 + 1 : ℕ) + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (k + 1 + 1)) := by
      refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
    rw [hconv]
    linarith

lemma sum_inv_sq_le_one (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
  have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ Finset.Icc 2 N := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.two_le, hp.1.2⟩
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.Icc 2 N, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
        have hk1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hk1_eq]
        have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [hk_pos.ne', (by linarith : (k : ℝ) - 1 ≠ 0)]; ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    _ ≤ 1 := by
        -- Telescope ∑_{k=2}^N (1/(k-1) - 1/k) = 1 - 1/N ≤ 1
        induction N with
        | zero => simp
        | succ m ih =>
          by_cases hm : m < 2
          · have hm' : m = 0 ∨ m = 1 := by omega
            rcases hm' with rfl | rfl <;> norm_num
          · push Not at hm
            have htele : ∀ M : ℕ, 2 ≤ M →
                ∑ k ∈ Finset.Icc 2 M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) = 1 - 1 / (M : ℝ) := by
              intro M hM
              induction M with
              | zero => omega
              | succ r ihr =>
                by_cases hr : r < 2
                · have hr' : r = 1 := by omega
                  subst hr'; norm_num
                · push Not at hr
                  have hIcc : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hIcc, Finset.sum_insert (by simp), ihr hr]
                  have : r + 1 - 1 = r := by omega
                  rw [this]; ring
            rw [htele (m + 1) (by omega)]
            have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
            linarith

/-- Harmonic half-moment of the divisor function:
$\sum_{n=1}^X \frac{\sqrt{\tau(n)}}{n} \le e^{8\sqrt{2} + 6} (\log X)^{\sqrt{2}}$ for all $X \ge 3$. -/
lemma sum_sqrt_divisors_div_n_le {X : ℕ} (hX : 3 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) / (n : ℝ) ≤
      Real.exp (8 * Real.sqrt 2 + 6) * (Real.log (X : ℝ)) ^ (Real.sqrt 2) := by
  set P := (Finset.Icc 1 X).filter Nat.Prime
  have h1 : ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) / (n : ℝ) ≤
      ∑ n ∈ smoothSet P X, Real.sqrt (n.divisors.card : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_smoothSet X) fun _ _ _ => by positivity
  have h2 := euler_product_le (fun n => Real.sqrt (n.divisors.card : ℝ))
    (fun _ => Real.sqrt_nonneg _) (by simp) sqrt_divisors_mul_le X P
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have h3 : ∏ p ∈ P, ∑ a ∈ Finset.range (X + 1),
        Real.sqrt (((p ^ a).divisors.card : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) ≤
      ∏ p ∈ P, Real.exp (Real.sqrt 2 / (p : ℝ) + 6 / ((p : ℝ) ^ 2)) := by
    refine prod_le_prod_real P _ _ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hle := prime_pow_sqrt_sum_le hp' X
    have hexp := Real.add_one_le_exp (Real.sqrt 2 / (p : ℝ) + 6 / ((p : ℝ) ^ 2))
    linarith
  rw [← Real.exp_sum] at h3
  have hsum_exp : ∑ p ∈ P, (Real.sqrt 2 / (p : ℝ) + 6 / ((p : ℝ) ^ 2)) ≤
      Real.sqrt 2 * Real.log (Real.log (X : ℝ)) + (8 * Real.sqrt 2 + 6) := by
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ p ∈ P, Real.sqrt 2 / (p : ℝ) =
        Real.sqrt 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    have hs2 : ∑ p ∈ P, 6 / ((p : ℝ) ^ 2) =
        6 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hs1, hs2]
    have hm1 := sum_inv_prime_le hX
    have hm2 := sum_inv_sq_le_one X
    nlinarith [Real.sqrt_nonneg 2]
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  calc ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) / (n : ℝ)
      ≤ Real.exp (∑ p ∈ P, (Real.sqrt 2 / (p : ℝ) + 6 / ((p : ℝ) ^ 2))) := h1.trans (h2.trans h3)
    _ ≤ Real.exp (Real.sqrt 2 * Real.log (Real.log (X : ℝ)) + (8 * Real.sqrt 2 + 6)) :=
        Real.exp_le_exp.mpr hsum_exp
    _ = Real.exp (8 * Real.sqrt 2 + 6) * Real.exp (Real.log (Real.log (X : ℝ)) * Real.sqrt 2) := by
        rw [Real.exp_add]; ring_nf
    _ = Real.exp (8 * Real.sqrt 2 + 6) * (Real.log (X : ℝ)) ^ (Real.sqrt 2) := by
        rw [Real.rpow_def_of_pos hlogX_pos]

/-- Exact prime-power decomposition of $\log n$:
for $1 \le n \le X$, $\log n = \sum_{p \le X \text{ prime}} \sum_{1 \le a \le X, p^a \mid n} \log p$. -/
lemma log_eq_sum_prime_pow_dvd {n X : ℕ} (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    Real.log (n : ℝ) =
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        ∑ _a ∈ (Finset.Icc 1 X).filter (fun a => p ^ a ∣ n), Real.log (p : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hn0
  have hlog : Real.log (n : ℝ) =
      ∑ p ∈ n.factorization.support, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    conv_lhs => rw [← hfac]
    rw [Finsupp.prod, Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      exact_mod_cast (pow_pos hp.1.pos _).ne'
  rw [hlog]
  have hinner : ∀ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
      ((Finset.Icc 1 X).filter (fun a => p ^ a ∣ n)).card = n.factorization p := by
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hleX : n.factorization p ≤ X := by
      have hpow : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have h2 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
      have h2p : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
        Nat.pow_le_pow_left hp'.two_le _
      omega
    have heq : (Finset.Icc 1 X).filter (fun a => p ^ a ∣ n) = Finset.Icc 1 (n.factorization p) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, hp'.pow_dvd_iff_le_factorization hn0]
      omega
    rw [heq, Nat.card_Icc]
    omega
  have hrhs : ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
        ∑ _a ∈ (Finset.Icc 1 X).filter (fun a => p ^ a ∣ n), Real.log (p : ℝ) =
      ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_const, nsmul_eq_mul, hinner p hp]
  rw [hrhs]
  refine Finset.sum_subset ?_ ?_
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.1.pos, (Nat.le_of_dvd (by omega) hp.2.1).trans hnX⟩, hp.1⟩
  · intro p _ hnot
    have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [this]

/-- Elementary upper bound $\log y \le 4 y^{1/4}$ for all $y \ge 1$. -/
lemma log_le_four_rpow_quarter {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 4 * y ^ ((1 : ℝ) / 4) := by
  have hy_pos : 0 < y := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos ((1 : ℝ) / 4))
  rw [Real.log_rpow hy_pos] at h1
  linarith

/-- Prime-power weighted sum bound: for all $y \ge 1$,
$\sum_{p^a \le y} \sqrt{a+1}\log p \le 40 y$. -/
lemma sum_prime_pow_sqrt_log_le {y : ℕ} (hy : 1 ≤ y) :
    ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime,
      ∑ a ∈ (Finset.Icc 1 y).filter (fun a => p ^ a ≤ y),
        Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ 40 * (y : ℝ) := by
  -- Split a = 1 and a ≥ 2
  have hsplit : ∀ p ∈ (Finset.Icc 1 y).filter Nat.Prime,
      ∑ a ∈ (Finset.Icc 1 y).filter (fun a => p ^ a ≤ y),
        Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) =
      Real.sqrt 2 * Real.log (p : ℝ) +
      ∑ a ∈ (Finset.Icc 2 y).filter (fun a => p ^ a ≤ y),
        Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hp_le : p ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hIcc : (Finset.Icc 1 y).filter (fun a => p ^ a ≤ y) =
        insert 1 ((Finset.Icc 2 y).filter (fun a => p ^ a ≤ y)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨ha1, hay⟩, hpa⟩
        by_cases h : a = 1
        · left; exact h
        · right; exact ⟨⟨by omega, hay⟩, hpa⟩
      · rintro (rfl | ⟨⟨ha2, hay⟩, hpa⟩)
        · exact ⟨⟨le_rfl, hy⟩, by simpa using hp_le⟩
        · exact ⟨⟨by omega, hay⟩, hpa⟩
    rw [hIcc, Finset.sum_insert (by simp)]
    norm_num
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Part 1: a = 1 gives √2 * θ(y) ≤ √2 * (4 log 2) * y ≤ 8 * y
  have hpart1 : ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime, Real.sqrt 2 * Real.log (p : ℝ) ≤
      8 * (y : ℝ) := by
    rw [← Finset.mul_sum]
    have hth := theta_le y
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_lt_log (by norm_num) (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
      rwa [Real.log_exp] at this
    have hsq2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hth_eq : ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime, Real.log (p : ℝ) = theta y := rfl
    rw [hth_eq]
    have h4 : 4 * Real.log 2 * (y : ℝ) ≤ 4 * (y : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have hth4 : theta y ≤ 4 * (y : ℝ) := hth.trans h4
    nlinarith [Real.sqrt_nonneg 2, Nat.cast_nonneg (α := ℝ) y]
  -- Part 2: a ≥ 2: only primes p ≤ √y contribute; for each such p, each term has √(a+1) log p ≤ a log p = log(p^a) ≤ log y,
  -- and number of a ≥ 2 with 2^a ≤ p^a ≤ y is at most 2 log y!
  have hpart2 : ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime,
        ∑ a ∈ (Finset.Icc 2 y).filter (fun a => p ^ a ≤ y),
          Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ 32 * (y : ℝ) := by
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    have hlog_nonneg : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg hy1
    have hfilter_sub : ∀ p ∈ (Finset.Icc 1 y).filter Nat.Prime,
        ∑ a ∈ (Finset.Icc 2 y).filter (fun a => p ^ a ≤ y),
          Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        if p ≤ Nat.sqrt y then 2 * (Real.log (y : ℝ)) ^ 2 else 0 := by
      intro p hp
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      split_ifs with hpsq
      · have hterm_le : ∀ a ∈ (Finset.Icc 2 y).filter (fun a => p ^ a ≤ y),
            Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (y : ℝ) := by
          intro a ha
          rw [Finset.mem_filter, Finset.mem_Icc] at ha
          have ha2 : 2 ≤ a := ha.1.1
          have hpa : p ^ a ≤ y := ha.2
          have hsq_le : Real.sqrt ((a + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
            rw [Real.sqrt_le_left (Nat.cast_nonneg a)]
            have : a + 1 ≤ a * a := by nlinarith
            exact_mod_cast (by rwa [sq] : a + 1 ≤ a ^ 2)
          have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
          calc Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ)
              ≤ (a : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hsq_le hlogp_nonneg
            _ = Real.log (((p ^ a : ℕ) : ℝ)) := by rw [Nat.cast_pow, Real.log_pow]
            _ ≤ Real.log (y : ℝ) := Real.log_le_log (by exact_mod_cast pow_pos hp'.pos a) (by exact_mod_cast hpa)
        have hcard_le : (((Finset.Icc 2 y).filter (fun a => p ^ a ≤ y)).card : ℝ) ≤
            2 * Real.log (y : ℝ) := by
          -- Every a in the filter satisfies 2^a ≤ p^a ≤ y, so a * log 2 ≤ log y, hence a ≤ 2 log y
          by_cases hemp : ((Finset.Icc 2 y).filter (fun a => p ^ a ≤ y)).Nonempty
          · set S := (Finset.Icc 2 y).filter (fun a => p ^ a ≤ y)
            set amax := S.max' hemp
            have hamax_mem : amax ∈ S := Finset.max'_mem S hemp
            have hcard_amax : S.card ≤ amax := by
              have hsub : S ⊆ Finset.Icc 1 amax := fun a ha => by
                rw [Finset.mem_Icc]
                exact ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1; omega,
                  Finset.le_max' S a ha⟩
              calc S.card ≤ (Finset.Icc 1 amax).card := Finset.card_le_card hsub
                _ = amax := by simp
            have h2pow : (2 : ℝ) ^ amax ≤ (y : ℝ) := by
              have hpa : p ^ amax ≤ y := (Finset.mem_filter.mp hamax_mem).2
              have h2p : 2 ^ amax ≤ p ^ amax := Nat.pow_le_pow_left hp'.two_le amax
              exact_mod_cast h2p.trans hpa
            have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
              have h1 : Real.exp (1 / 2) < 2 := by
                have h2 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
                have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
                  rw [← Real.exp_nat_mul]; norm_num
                nlinarith [Real.exp_pos (1 / 2)]
              have := Real.log_lt_log (Real.exp_pos _) h1
              rwa [Real.log_exp] at this
            have hlog_amax : (amax : ℝ) * Real.log 2 ≤ Real.log (y : ℝ) := by
              rw [← Real.log_pow]
              exact Real.log_le_log (by positivity) h2pow
            have hcard_real : (S.card : ℝ) ≤ (amax : ℝ) := by exact_mod_cast hcard_amax
            nlinarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
            linarith
        calc ∑ a ∈ (Finset.Icc 2 y).filter (fun a => p ^ a ≤ y),
              Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ)
            ≤ ∑ _a ∈ (Finset.Icc 2 y).filter (fun a => p ^ a ≤ y), Real.log (y : ℝ) :=
              Finset.sum_le_sum hterm_le
          _ = (((Finset.Icc 2 y).filter (fun a => p ^ a ≤ y)).card : ℝ) * Real.log (y : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * Real.log (y : ℝ)) * Real.log (y : ℝ) :=
              mul_le_mul_of_nonneg_right hcard_le hlog_nonneg
          _ = 2 * (Real.log (y : ℝ)) ^ 2 := by ring
      · apply le_of_eq
        apply Finset.sum_eq_zero
        intro a ha
        rw [Finset.mem_filter, Finset.mem_Icc] at ha
        exfalso
        have hp_sq : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp'.pos ha.1.1
        have hp_sq_le : p * p ≤ y := by
          have : p * p = p ^ 2 := by ring
          omega
        exact hpsq (Nat.le_sqrt.mpr hp_sq_le)
    have hsq_card : (((Finset.Icc 1 y).filter Nat.Prime).filter (· ≤ Nat.sqrt y)).card ≤ Nat.sqrt y := by
      have hsub : ((Finset.Icc 1 y).filter Nat.Prime).filter (· ≤ Nat.sqrt y) ⊆
          Finset.Icc 1 (Nat.sqrt y) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.1.1, hp.2⟩
      calc (((Finset.Icc 1 y).filter Nat.Prime).filter (· ≤ Nat.sqrt y)).card
          ≤ (Finset.Icc 1 (Nat.sqrt y)).card := Finset.card_le_card hsub
        _ = Nat.sqrt y := by simp
    have hsq_real : (Nat.sqrt y : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq_nat : (Nat.sqrt y : ℝ) ^ 2 ≤ (y : ℝ) := by
        have := Nat.sqrt_le y
        exact_mod_cast (by rwa [sq] : Nat.sqrt y ^ 2 ≤ y)
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (Nat.cast_nonneg _) hy_pos.le).mpr hsq_nat
    have hlog4 := log_le_four_rpow_quarter hy1
    have hlog_sq : (Real.log (y : ℝ)) ^ 2 ≤ 16 * (y : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (Real.log (y : ℝ)) ^ 2 ≤ (4 * (y : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ hlog_nonneg hlog4 2
      have h2 : (4 * (y : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 16 * (y : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((y : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hy_pos.le]
        norm_num
      linarith
    calc ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime,
          ∑ a ∈ (Finset.Icc 2 y).filter (fun a => p ^ a ≤ y),
            Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime,
            if p ≤ Nat.sqrt y then 2 * (Real.log (y : ℝ)) ^ 2 else 0 :=
          Finset.sum_le_sum hfilter_sub
      _ = (((Finset.Icc 1 y).filter Nat.Prime).filter (· ≤ Nat.sqrt y)).card *
            (2 * (Real.log (y : ℝ)) ^ 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.sqrt y : ℝ) * (2 * (Real.log (y : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hsq_card) (by positivity)
      _ ≤ (y : ℝ) ^ ((1 : ℝ) / 2) * (2 * (16 * (y : ℝ) ^ ((1 : ℝ) / 2))) := by
          refine mul_le_mul hsq_real (by linarith) (by positivity) (by positivity)
      _ = 32 * ((y : ℝ) ^ ((1 : ℝ) / 2) * (y : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ = 32 * (y : ℝ) := by
          rw [← Real.rpow_add hy_pos]; norm_num
  linarith [hpart1, hpart2]

/-- Log-weighted half-moment bound:
$\sum_{n=1}^X \sqrt{\tau(n)} \log n \le 40 e^{8\sqrt{2}+6} X (\log X)^{\sqrt{2}}$ for $X \ge 3$. -/
lemma sum_sqrt_divisors_mul_log_le {X : ℕ} (hX : 3 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) * Real.log (n : ℝ) ≤
      40 * Real.exp (8 * Real.sqrt 2 + 6) * (X : ℝ) * (Real.log (X : ℝ)) ^ (Real.sqrt 2) := by
  set P := (Finset.Icc 1 X).filter Nat.Prime
  have h1 :
      ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) * Real.log (n : ℝ) =
      ∑ p ∈ P, ∑ a ∈ Finset.Icc 1 X,
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => p ^ a ∣ n),
          Real.sqrt (n.divisors.card : ℝ) * Real.log (p : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) * Real.log (n : ℝ)
        = ∑ n ∈ Finset.Icc 1 X,
            ∑ p ∈ P, ∑ a ∈ (Finset.Icc 1 X).filter (fun a => p ^ a ∣ n),
              Real.sqrt (n.divisors.card : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          rw [log_eq_sum_prime_pow_dvd hn.1 hn.2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
      _ = ∑ p ∈ P, ∑ n ∈ Finset.Icc 1 X,
            ∑ a ∈ Finset.Icc 1 X,
              if p ^ a ∣ n then Real.sqrt (n.divisors.card : ℝ) * Real.log (p : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun n _ => Finset.sum_filter _ _
      _ = ∑ p ∈ P, ∑ a ∈ Finset.Icc 1 X,
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n => p ^ a ∣ n),
              Real.sqrt (n.divisors.card : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => (Finset.sum_filter _ _).symm
  -- Reindex n = m * p^a with 1 ≤ m ≤ X / p^a and apply submultiplicativity
  have h2 :
      ∑ p ∈ P, ∑ a ∈ Finset.Icc 1 X,
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => p ^ a ∣ n),
          Real.sqrt (n.divisors.card : ℝ) * Real.log (p : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 X, Real.sqrt (m.divisors.card : ℝ) *
        ∑ p ∈ (Finset.Icc 1 (X / m)).filter Nat.Prime,
          ∑ a ∈ (Finset.Icc 1 (X / m)).filter (fun a => p ^ a ≤ X / m),
            Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have hinner : ∀ p ∈ P, ∀ a ∈ Finset.Icc 1 X,
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => p ^ a ∣ n),
          Real.sqrt (n.divisors.card : ℝ) * Real.log (p : ℝ) ≤
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m * p ^ a ≤ X),
          Real.sqrt (m.divisors.card : ℝ) * (Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      intro p hp a _
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      have hpa_pos : 0 < p ^ a := pow_pos hp'.pos a
      have hbij : (Finset.Icc 1 X).filter (fun n => p ^ a ∣ n) =
          ((Finset.Icc 1 X).filter (fun m => m * p ^ a ≤ X)).image (fun m => m * p ^ a) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hn1, hnX⟩, ⟨m, rfl⟩⟩
          have hm1 : 1 ≤ m := by
            by_contra hm0
            have : m = 0 := by omega
            subst this; simp at hn1
          have hmX : m ≤ X := by
            have : m ≤ p ^ a * m := Nat.le_mul_of_pos_left m hpa_pos
            omega
          exact ⟨m, ⟨⟨hm1, hmX⟩, by rw [mul_comm]; exact hnX⟩, mul_comm m (p ^ a)⟩
        · rintro ⟨m, ⟨⟨hm1, _⟩, hmpX⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos (by omega) hpa_pos, hmpX⟩, dvd_mul_left (p ^ a) m⟩
      rw [hbij, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hpa_pos hxy)]
      refine Finset.sum_le_sum fun m _ => ?_
      have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
      have hmul := sqrt_divisors_mul_le m (p ^ a)
      rw [divisors_card_prime_pow hp' a] at hmul
      calc Real.sqrt ((m * p ^ a).divisors.card : ℝ) * Real.log (p : ℝ)
          ≤ (Real.sqrt (m.divisors.card : ℝ) * Real.sqrt ((a + 1 : ℕ) : ℝ)) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hmul hlogp_nonneg
        _ = Real.sqrt (m.divisors.card : ℝ) * (Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
            ring
    calc ∑ p ∈ P, ∑ a ∈ Finset.Icc 1 X,
          ∑ n ∈ (Finset.Icc 1 X).filter (fun n => p ^ a ∣ n),
            Real.sqrt (n.divisors.card : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ P, ∑ a ∈ Finset.Icc 1 X,
            ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m * p ^ a ≤ X),
              Real.sqrt (m.divisors.card : ℝ) * (Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun a ha => hinner p hp a ha
      _ = ∑ m ∈ Finset.Icc 1 X, Real.sqrt (m.divisors.card : ℝ) *
            ∑ p ∈ P, ∑ a ∈ (Finset.Icc 1 X).filter (fun a => p ^ a ≤ X / m),
              Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
          have hswap1 : ∀ p ∈ P,
              ∑ a ∈ Finset.Icc 1 X,
                ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m * p ^ a ≤ X),
                  Real.sqrt (m.divisors.card : ℝ) * (Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) =
              ∑ m ∈ Finset.Icc 1 X,
                ∑ a ∈ (Finset.Icc 1 X).filter (fun a => p ^ a ≤ X / m),
                  Real.sqrt (m.divisors.card : ℝ) * (Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
            intro p _
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun a _ => ?_
            have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
            have hiff : m * p ^ a ≤ X ↔ p ^ a ≤ X / m := by
              rw [Nat.le_div_iff_mul_le hm_pos, mul_comm]
            simp only [hiff]
          rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.Icc 1 X, Real.sqrt (m.divisors.card : ℝ) *
            ∑ p ∈ (Finset.Icc 1 (X / m)).filter Nat.Prime,
              ∑ a ∈ (Finset.Icc 1 (X / m)).filter (fun a => p ^ a ≤ X / m),
                Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          have hsubP : ∀ p ∈ P,
              ∑ a ∈ (Finset.Icc 1 X).filter (fun a => p ^ a ≤ X / m),
                Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) =
              if p ∈ (Finset.Icc 1 (X / m)).filter Nat.Prime then
                ∑ a ∈ (Finset.Icc 1 (X / m)).filter (fun a => p ^ a ≤ X / m),
                  Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ)
              else 0 := by
            intro p hp
            have hp' : p.Prime := (Finset.mem_filter.mp hp).2
            split_ifs with hpm
            · refine Finset.sum_congr ?_ fun _ _ => rfl
              ext a
              simp only [Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨⟨ha1, _⟩, hpa⟩
                have ha_lt : a < 2 ^ a := Nat.lt_two_pow_self
                have h2p : 2 ^ a ≤ p ^ a := Nat.pow_le_pow_left hp'.two_le a
                exact ⟨⟨ha1, by omega⟩, hpa⟩
              · rintro ⟨⟨ha1, ha_xm⟩, hpa⟩
                exact ⟨⟨ha1, ha_xm.trans (Nat.div_le_self X m)⟩, hpa⟩
            · apply Finset.sum_eq_zero
              intro a ha
              rw [Finset.mem_filter, Finset.mem_Icc] at ha
              exfalso
              apply hpm
              rw [Finset.mem_filter, Finset.mem_Icc]
              have hp_le_pa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
              exact ⟨⟨hp'.pos, hp_le_pa.trans ha.2⟩, hp'⟩
          rw [Finset.sum_congr rfl hsubP, ← Finset.sum_filter]
          have hfilt : P.filter (fun p => p ∈ (Finset.Icc 1 (X / m)).filter Nat.Prime) =
              (Finset.Icc 1 (X / m)).filter Nat.Prime := by
            ext p
            simp only [P, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨_, h⟩; exact h
            · rintro ⟨⟨h1, h2⟩, hp⟩
              exact ⟨⟨⟨h1, h2.trans (Nat.div_le_self X m)⟩, hp⟩, ⟨⟨h1, h2⟩, hp⟩⟩
          rw [hfilt]
  have h3 :
      ∑ m ∈ Finset.Icc 1 X, Real.sqrt (m.divisors.card : ℝ) *
        ∑ p ∈ (Finset.Icc 1 (X / m)).filter Nat.Prime,
          ∑ a ∈ (Finset.Icc 1 (X / m)).filter (fun a => p ^ a ≤ X / m),
            Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      40 * (X : ℝ) * ∑ m ∈ Finset.Icc 1 X, Real.sqrt (m.divisors.card : ℝ) / (m : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hxm_ge1 : 1 ≤ X / m := Nat.div_pos hm.2 (by omega)
    have hinner_le := sum_prime_pow_sqrt_log_le hxm_ge1
    have hxm_real : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast Nat.div_mul_le_self X m
    calc Real.sqrt (m.divisors.card : ℝ) *
          ∑ p ∈ (Finset.Icc 1 (X / m)).filter Nat.Prime,
            ∑ a ∈ (Finset.Icc 1 (X / m)).filter (fun a => p ^ a ≤ X / m),
              Real.sqrt ((a + 1 : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ Real.sqrt (m.divisors.card : ℝ) * (40 * ((X / m : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (m.divisors.card : ℝ) * (40 * ((X : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ = 40 * (X : ℝ) * (Real.sqrt (m.divisors.card : ℝ) / (m : ℝ)) := by ring
  have h4 := sum_sqrt_divisors_div_n_le hX
  calc ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) * Real.log (n : ℝ)
      ≤ 40 * (X : ℝ) * ∑ m ∈ Finset.Icc 1 X, Real.sqrt (m.divisors.card : ℝ) / (m : ℝ) := by
        rw [h1]; exact h2.trans h3
    _ ≤ 40 * (X : ℝ) * (Real.exp (8 * Real.sqrt 2 + 6) * (Real.log (X : ℝ)) ^ (Real.sqrt 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 40 * Real.exp (8 * Real.sqrt 2 + 6) * (X : ℝ) * (Real.log (X : ℝ)) ^ (Real.sqrt 2) := by
        ring

/-- Half-moment bound for the divisor function:
there exists $C > 0$ such that for all $X \ge 3$,
$\sum_{n=1}^X \sqrt{\tau(n)} \le C X (\log X)^{\sqrt{2} - 1}$. -/
lemma sum_sqrt_divisors_le {X : ℕ} (hX : 3 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) ≤
      (80 * Real.exp (8 * Real.sqrt 2 + 6) + 1) * (X : ℝ) *
        (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_gt_one : (1 : ℝ) < Real.log (X : ℝ) := by
    have h3 : Real.exp 1 < (X : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
        (by exact_mod_cast hX)
    have := Real.log_lt_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  -- Split Icc 1 X into n ≤ Nat.sqrt X and n > Nat.sqrt X
  have hsplit : ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) =
      ∑ n ∈ (Finset.Icc 1 X).filter (· ≤ Nat.sqrt X), Real.sqrt (n.divisors.card : ℝ) +
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n ≤ Nat.sqrt X), Real.sqrt (n.divisors.card : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Small n ≤ √X: τ(n) ≤ n ≤ √X, so √τ(n) ≤ X^(1/4), count ≤ √X, total ≤ X^(3/4) ≤ X ≤ X (log X)^(√2 - 1)
  have hsmall : ∑ n ∈ (Finset.Icc 1 X).filter (· ≤ Nat.sqrt X), Real.sqrt (n.divisors.card : ℝ) ≤
      (X : ℝ) * (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1) := by
    have hcard : ((Finset.Icc 1 X).filter (· ≤ Nat.sqrt X)).card ≤ Nat.sqrt X := by
      have hsub : (Finset.Icc 1 X).filter (· ≤ Nat.sqrt X) ⊆ Finset.Icc 1 (Nat.sqrt X) := by
        intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; exact ⟨hn.1.1, hn.2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hterm : ∀ n ∈ (Finset.Icc 1 X).filter (· ≤ Nat.sqrt X),
        Real.sqrt (n.divisors.card : ℝ) ≤ (Nat.sqrt X : ℝ) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have htau_le : n.divisors.card ≤ n := by
        have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd => by
          rw [Nat.mem_divisors] at hd
          rw [Finset.mem_Icc]
          exact ⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), Nat.le_of_dvd (by omega) hd.1⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      have hle_sq : (n.divisors.card : ℝ) ≤ (Nat.sqrt X : ℝ) ^ 2 := by
        have : n.divisors.card ≤ Nat.sqrt X := htau_le.trans hn.2
        have h1 : n.divisors.card ≤ Nat.sqrt X * Nat.sqrt X :=
          this.trans (Nat.le_mul_self (Nat.sqrt X))
        exact_mod_cast (by rwa [sq] : n.divisors.card ≤ Nat.sqrt X ^ 2)
      calc Real.sqrt (n.divisors.card : ℝ)
          ≤ Real.sqrt ((Nat.sqrt X : ℝ) ^ 2) := Real.sqrt_le_sqrt hle_sq
        _ = (Nat.sqrt X : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
    have hsq_le_X : (Nat.sqrt X : ℝ) * (Nat.sqrt X : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast Nat.sqrt_le X
    have hrpow_ge_one : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1) := by
      have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      exact Real.one_le_rpow hlogX_gt_one.le (by linarith)
    calc ∑ n ∈ (Finset.Icc 1 X).filter (· ≤ Nat.sqrt X), Real.sqrt (n.divisors.card : ℝ)
        ≤ ∑ _n ∈ (Finset.Icc 1 X).filter (· ≤ Nat.sqrt X), (Nat.sqrt X : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Icc 1 X).filter (· ≤ Nat.sqrt X)).card : ℝ) * (Nat.sqrt X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.sqrt X : ℝ) * (Nat.sqrt X : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
      _ ≤ (X : ℝ) := hsq_le_X
      _ ≤ (X : ℝ) * (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1) := by nlinarith
  -- Large n > √X: n^2 > X, so 2 log n > log X, i.e., log n ≥ (1/2) log X
  have hlarge : ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n ≤ Nat.sqrt X),
        Real.sqrt (n.divisors.card : ℝ) ≤
      80 * Real.exp (8 * Real.sqrt 2 + 6) * (X : ℝ) *
        (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1) := by
    have hhalf : ((1 / 2 : ℝ) * Real.log (X : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n ≤ Nat.sqrt X),
          Real.sqrt (n.divisors.card : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) * Real.log (n : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n ≤ Nat.sqrt X),
            (1 / 2 * Real.log (X : ℝ)) * Real.sqrt (n.divisors.card : ℝ)
          ≤ ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n ≤ Nat.sqrt X),
              Real.sqrt (n.divisors.card : ℝ) * Real.log (n : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [Finset.mem_filter, Finset.mem_Icc] at hn
            have hnsq : X < n * n := by
              have hgt : Nat.sqrt X < n := by omega
              have := Nat.lt_succ_sqrt X
              nlinarith
            have hlog_ge : 1 / 2 * Real.log (X : ℝ) ≤ Real.log (n : ℝ) := by
              have hX_lt : (X : ℝ) < (n : ℝ) ^ 2 := by
                exact_mod_cast (by rwa [sq] : X < n ^ 2)
              have hlog_lt := Real.log_lt_log hX_pos hX_lt
              rw [Real.log_pow] at hlog_lt
              push_cast at hlog_lt
              linarith
            have hsq_nn : 0 ≤ Real.sqrt (n.divisors.card : ℝ) := Real.sqrt_nonneg _
            nlinarith
        _ ≤ ∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ) * Real.log (n : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
            rw [Finset.mem_Icc] at hn
            have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn.1)
            exact mul_nonneg (Real.sqrt_nonneg _) hlog_nn
    have hlog_bd := sum_sqrt_divisors_mul_log_le hX
    have hcomb : ((1 / 2 : ℝ) * Real.log (X : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n ≤ Nat.sqrt X),
          Real.sqrt (n.divisors.card : ℝ) ≤
        ((1 / 2 : ℝ) * Real.log (X : ℝ)) *
          (80 * Real.exp (8 * Real.sqrt 2 + 6) * (X : ℝ) *
            (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1)) := by
      have hrpow : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1) =
          (Real.log (X : ℝ)) ^ (Real.sqrt 2) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (X : ℝ))]
        rw [← Real.rpow_add hlogX_pos]
        ring_nf
      calc ((1 / 2 : ℝ) * Real.log (X : ℝ)) *
            ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ n ≤ Nat.sqrt X),
              Real.sqrt (n.divisors.card : ℝ)
          ≤ 40 * Real.exp (8 * Real.sqrt 2 + 6) * (X : ℝ) * (Real.log (X : ℝ)) ^ (Real.sqrt 2) :=
            hhalf.trans hlog_bd
        _ = ((1 / 2 : ℝ) * Real.log (X : ℝ)) *
              (80 * Real.exp (8 * Real.sqrt 2 + 6) * (X : ℝ) *
                (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1)) := by
            rw [← hrpow]; ring
    exact le_of_mul_le_mul_left hcomb (by positivity)
  rw [hsplit]
  linarith [hsmall, hlarge]

end Erdos673
