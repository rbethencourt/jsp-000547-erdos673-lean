module

public import Erdos673.Elementary
public import Erdos673.DivisorHalfMoment
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section

open Filter Asymptotics Finset Real
open scoped Topology

namespace Erdos673

/-- Exact Dirichlet divisor sum identity:
$\sum_{n=1}^X \tau(n) = \sum_{d=1}^X \lfloor X / d \rfloor$. -/
lemma sum_divisors_card_eq (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) =
      ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ) := by
  have hcard : ∀ d ∈ Finset.Icc 1 X, ((Finset.Icc 1 X).filter (d ∣ ·)).card = X / d := by
    intro d hd
    have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
    have hbij : (Finset.Icc 1 X).filter (d ∣ ·) = (Finset.Icc 1 (X / d)).image (d * ·) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnX⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have hk : k = 0 := by omega
          subst hk; omega
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
      · rintro ⟨k, ⟨hk1, hkX⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hd_pos (by omega), ?_⟩, dvd_mul_right d k⟩
        exact (Nat.le_div_iff_mul_le hd_pos).mp hkX |> fun h => by linarith
    rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos.ne')]
    simp
  calc ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ)
      = ∑ n ∈ Finset.Icc 1 X, ∑ _d ∈ n.divisors, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => by simp
    _ = ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X, if d ∣ n then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hdn, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega), (Nat.le_of_dvd (by omega) hdn).trans hn.2⟩, hdn⟩
        · rintro ⟨_, hdn⟩
          exact ⟨hdn, by omega⟩
    _ = ∑ d ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 X, if d ∣ n then (1 : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard d hd]

lemma sum_divisors_card_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) := by
  rw [sum_divisors_card_eq]
  have h1 : ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ) ≤
      (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hd).1; omega : 0 < d)
    rw [mul_one_div, le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self X d
  exact h1.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hX) (Nat.cast_nonneg X))

lemma sum_divisors_card_ge {X : ℕ} (hX : 1 ≤ X) :
    (X : ℝ) * Real.log (X : ℝ) - (X : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) := by
  rw [sum_divisors_card_eq]
  have h1 : (X : ℝ) * (∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d : ℝ)) - (X : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 X, ((X / d : ℕ) : ℝ) := by
    have hX_sum : (X : ℝ) = ∑ _d ∈ Finset.Icc 1 X, (1 : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    conv_lhs => rhs; rw [hX_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos_nat : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos_nat
    have hmod : X < (X / d + 1) * d := by
      have := Nat.div_add_mod X d
      have := Nat.mod_lt X hd_pos_nat
      nlinarith
    have hmod' : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hmod
    rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  have hlog_le : Real.log (X : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast (by omega : X ≤ X + 1))
  have hharm := log_le_harmonic X
  nlinarith [Nat.cast_nonneg (α := ℝ) X]

/-- Pointwise lower bound combining the telescoping log inequality with the square-root cutoff:
for any $K \ge 1$ and $1 \le n \le X$ with $X \ge 2$,
$(1 - 1/K)\tau(n) - 1 - \sqrt{K \log X}\sqrt{\tau(n)} \le G(n)$. -/
lemma G_ge_cutoff {n X : ℕ} {K : ℝ} (hn1 : 1 ≤ n) (hnX : n ≤ X) (hX : 2 ≤ X) (hK : 1 ≤ K) :
    (1 - 1 / K) * (n.divisors.card : ℝ) - 1 -
        Real.sqrt (K * Real.log (X : ℝ)) * Real.sqrt (n.divisors.card : ℝ) ≤ G n := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hbig : K * Real.log (X : ℝ) ≤ (n.divisors.card : ℝ)
  · have hG := G_ge_divisors_sub_one_sub_log (by omega : 0 < n)
    have hlogn : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnX)
    have h1K : Real.log (X : ℝ) ≤ (1 / K) * (n.divisors.card : ℝ) := by
      have hK_pos : 0 < K := by linarith
      rw [one_div_mul_eq_div, le_div_iff₀ hK_pos]
      linarith
    have hsq_nn : 0 ≤ Real.sqrt (K * Real.log (X : ℝ)) * Real.sqrt (n.divisors.card : ℝ) := by
      positivity
    linarith
  · push Not at hbig
    have htau_le : (n.divisors.card : ℝ) ≤
        Real.sqrt (K * Real.log (X : ℝ)) * Real.sqrt (n.divisors.card : ℝ) := by
      have hsq : Real.sqrt (n.divisors.card : ℝ) ≤ Real.sqrt (K * Real.log (X : ℝ)) :=
        Real.sqrt_le_sqrt hbig.le
      calc (n.divisors.card : ℝ)
          = Real.sqrt (n.divisors.card : ℝ) * Real.sqrt (n.divisors.card : ℝ) :=
            (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ Real.sqrt (K * Real.log (X : ℝ)) * Real.sqrt (n.divisors.card : ℝ) :=
            mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    have h1K_le : (1 - 1 / K) * (n.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
      have hK_pos : 0 < K := by linarith
      have : 0 ≤ (1 / K) * (n.divisors.card : ℝ) := by positivity
      linarith
    have hG0 := G_nonneg n
    linarith

/-- Key ratio limit: $\frac{1}{X \log X} \sum_{n=1}^X G(n) \to 1$ as $X \to \infty$. -/
lemma tendsto_sum_G_div_X_log_X :
    Tendsto (fun X : ℕ ↦ (∑ n ∈ Finset.Icc 1 X, G n) / ((X : ℝ) * Real.log (X : ℝ)))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C₀ : ℝ := 80 * Real.exp (8 * Real.sqrt 2 + 6) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  set K : ℝ := max 1 (3 / ε)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have h1K_lt : 1 / K ≤ ε / 3 := by
    rw [div_le_iff₀ hK_pos]
    have h3 : 3 / ε ≤ K := le_max_right _ _
    have := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ ε / 3)
    have heq : ε / 3 * (3 / ε) = 1 := by field_simp [hε.ne']
    linarith
  -- Exponent α = 3/2 - √2 > 0
  set α : ℝ := 3 / 2 - Real.sqrt 2
  have hα_pos : 0 < α := by
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp only [α]; linarith
  -- We need log X large enough that:
  --   2 / log X < ε / 3   and   C₀ * √K / (log X)^α < ε / 3
  set L : ℝ := max 2 (max (6 / ε + 1) (((3 * C₀ * Real.sqrt K / ε) + 1) ^ (1 / α) + 1))
  set N₀ : ℕ := max 3 (Nat.ceil (Real.exp L) + 1)
  refine ⟨N₀, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL_lt_logX : L < Real.log (X : ℝ) := by
    have hceil : Real.exp L < (X : ℝ) := by
      have h1 : Real.exp L ≤ (Nat.ceil (Real.exp L) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (Real.exp L) + 1 ≤ X := le_trans (le_max_right _ _) hX
      have h2' : (Nat.ceil (Real.exp L) : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast h2
      linarith
    have := Real.log_lt_log (Real.exp_pos L) hceil
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have : (2 : ℝ) ≤ L := le_max_left _ _
    linarith
  -- Upper bound on ratio: ≤ 1 + 1 / log X < 1 + ε
  have hupper : (∑ n ∈ Finset.Icc 1 X, G n) / ((X : ℝ) * Real.log (X : ℝ)) ≤
      1 + 1 / Real.log (X : ℝ) := by
    have hsum_le : ∑ n ∈ Finset.Icc 1 X, G n ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) := by
      calc ∑ n ∈ Finset.Icc 1 X, G n
          ≤ ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) :=
            Finset.sum_le_sum fun n _ => G_le_divisors_card n
        _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) := sum_divisors_card_le (by omega)
    rw [div_le_iff₀ (mul_pos hX_pos hlogX_pos)]
    have heq : (1 + 1 / Real.log (X : ℝ)) * ((X : ℝ) * Real.log (X : ℝ)) =
        (X : ℝ) * (1 + Real.log (X : ℝ)) := by field_simp [hlogX_pos.ne']; ring
    linarith
  -- Lower bound on ratio: ≥ 1 - 1/K - 2/log X - C₀ √K / (log X)^α
  have hlower : 1 - 1 / K - 2 / Real.log (X : ℝ) -
      C₀ * Real.sqrt K / (Real.log (X : ℝ)) ^ α ≤
      (∑ n ∈ Finset.Icc 1 X, G n) / ((X : ℝ) * Real.log (X : ℝ)) := by
    have hsum_ge :
        (1 - 1 / K) * ((X : ℝ) * Real.log (X : ℝ) - (X : ℝ)) - (X : ℝ) -
          Real.sqrt (K * Real.log (X : ℝ)) *
            (C₀ * (X : ℝ) * (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1)) ≤
        ∑ n ∈ Finset.Icc 1 X, G n := by
      have hpw :
          ∑ n ∈ Finset.Icc 1 X,
            ((1 - 1 / K) * (n.divisors.card : ℝ) - 1 -
              Real.sqrt (K * Real.log (X : ℝ)) * Real.sqrt (n.divisors.card : ℝ)) ≤
          ∑ n ∈ Finset.Icc 1 X, G n :=
        Finset.sum_le_sum fun n hn => by
          rw [Finset.mem_Icc] at hn
          exact G_ge_cutoff hn.1 hn.2 (by omega) hK1
      have hrew :
          ∑ n ∈ Finset.Icc 1 X,
            ((1 - 1 / K) * (n.divisors.card : ℝ) - 1 -
              Real.sqrt (K * Real.log (X : ℝ)) * Real.sqrt (n.divisors.card : ℝ)) =
          (1 - 1 / K) * (∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ)) - (X : ℝ) -
            Real.sqrt (K * Real.log (X : ℝ)) *
              (∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ)) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
          nsmul_eq_mul, mul_one]
        simp
      rw [hrew] at hpw
      have htau_ge := sum_divisors_card_ge (by omega : 1 ≤ X)
      have hhalf_le := sum_sqrt_divisors_le hX3
      have h1K_nn : 0 ≤ 1 - 1 / K := by
        have : 1 / K ≤ 1 := by rw [div_le_one hK_pos]; exact hK1
        linarith
      have hterm1 : (1 - 1 / K) * ((X : ℝ) * Real.log (X : ℝ) - (X : ℝ)) ≤
          (1 - 1 / K) * ∑ n ∈ Finset.Icc 1 X, (n.divisors.card : ℝ) :=
        mul_le_mul_of_nonneg_left htau_ge h1K_nn
      have hterm2 : Real.sqrt (K * Real.log (X : ℝ)) *
            (∑ n ∈ Finset.Icc 1 X, Real.sqrt (n.divisors.card : ℝ)) ≤
          Real.sqrt (K * Real.log (X : ℝ)) *
            (C₀ * (X : ℝ) * (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1)) :=
        mul_le_mul_of_nonneg_left hhalf_le (Real.sqrt_nonneg _)
      linarith
    -- Simplify √(K log X) * (log X)^(√2 - 1) / log X = √K / (log X)^α
    have hrpow_id :
        Real.sqrt (K * Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ (Real.sqrt 2 - 1) =
        Real.sqrt K * (Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ α) := by
      rw [Real.sqrt_mul hK_pos.le, Real.sqrt_eq_rpow (Real.log (X : ℝ)),
        mul_assoc, ← Real.rpow_add hlogX_pos]
      have hdiv : Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ α =
          (Real.log (X : ℝ)) ^ (1 - α) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (Real.log (X : ℝ))]
        rw [← Real.rpow_sub hlogX_pos]
      rw [hdiv]
      congr 2
      dsimp only [α]; ring
    rw [le_div_iff₀ (mul_pos hX_pos hlogX_pos)]
    have hmul_lhs :
        (1 - 1 / K - 2 / Real.log (X : ℝ) - C₀ * Real.sqrt K / (Real.log (X : ℝ)) ^ α) *
          ((X : ℝ) * Real.log (X : ℝ)) =
        (1 - 1 / K) * ((X : ℝ) * Real.log (X : ℝ)) - 2 * (X : ℝ) -
          C₀ * (X : ℝ) * (Real.sqrt K * (Real.log (X : ℝ) / (Real.log (X : ℝ)) ^ α)) := by
      field_simp [hlogX_pos.ne', (Real.rpow_pos_of_pos hlogX_pos α).ne']
    rw [hmul_lhs, ← hrpow_id]
    have hX_1K : (1 - 1 / K) * (X : ℝ) ≤ (X : ℝ) := by
      have : 0 ≤ (1 / K) * (X : ℝ) := by positivity
      linarith
    linarith
  -- Bound the error terms by ε / 3 each
  have h2log : 2 / Real.log (X : ℝ) < ε / 3 := by
    have h1 : 6 / ε + 1 ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
    have hgt : 6 / ε < Real.log (X : ℝ) := by linarith
    rw [div_lt_iff₀ hlogX_pos]
    have := mul_lt_mul_of_pos_left hgt (by linarith : 0 < ε / 3)
    have heq : ε / 3 * (6 / ε) = 2 := by field_simp [hε.ne']; ring
    linarith
  have herr3 : C₀ * Real.sqrt K / (Real.log (X : ℝ)) ^ α < ε / 3 := by
    have hB_pos : 0 < 3 * C₀ * Real.sqrt K / ε + 1 := by positivity
    have hL2 : (3 * C₀ * Real.sqrt K / ε + 1) ^ (1 / α) + 1 ≤ L :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hlt_base : (3 * C₀ * Real.sqrt K / ε + 1) ^ (1 / α) < Real.log (X : ℝ) := by linarith
    have hlt_pow : ((3 * C₀ * Real.sqrt K / ε + 1) ^ (1 / α)) ^ α < (Real.log (X : ℝ)) ^ α :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hB_pos.le _) hlt_base hα_pos
    rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at hlt_pow
    have hgt : 3 * C₀ * Real.sqrt K / ε < (Real.log (X : ℝ)) ^ α := by linarith
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hlogX_pos α)]
    have := mul_lt_mul_of_pos_left hgt (by linarith : 0 < ε / 3)
    have heq : ε / 3 * (3 * C₀ * Real.sqrt K / ε) = C₀ * Real.sqrt K := by field_simp [hε.ne']
    linarith
  have h1log : 1 / Real.log (X : ℝ) < ε := by
    have h2eq : 2 / Real.log (X : ℝ) = 2 * (1 / Real.log (X : ℝ)) := by ring
    have : (0 : ℝ) < 1 / Real.log (X : ℝ) := by positivity
    linarith [h2log, h2eq]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/--
Erdős Problem #673, Part (ii) (`JSP-000547`):
$\sum_{n=1}^X G(n) \sim X \log X$ as $X \to \infty$.
-/
theorem erdos_673.parts.ii :
    (fun X : ℕ ↦ ∑ n ∈ Finset.Icc 1 X, G n) ~[atTop] fun X : ℕ ↦ (X : ℝ) * log X := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact tendsto_sum_G_div_X_log_X
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    exact (mul_pos hX_pos hlog_pos).ne'

/--
Erdős Problem #673, average variant (`JSP-000547`):
$\frac{1}{X} \sum_{n=1}^X G(n) \to \infty$ as $X \to \infty$.
-/
theorem erdos_673.variants.average :
    Tendsto (fun X : ℕ ↦ (∑ n ∈ Finset.Icc 1 X, G n) / X) atTop atTop := by
  have h1 := tendsto_sum_G_div_X_log_X
  have hlog : Tendsto (fun X : ℕ ↦ Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun X : ℕ ↦
      ((∑ n ∈ Finset.Icc 1 X, G n) / ((X : ℝ) * Real.log (X : ℝ))) * Real.log (X : ℝ))
      atTop atTop :=
    Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1) h1 hlog
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hlog_ne : Real.log (X : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
  field_simp [hlog_ne]

end Erdos673
