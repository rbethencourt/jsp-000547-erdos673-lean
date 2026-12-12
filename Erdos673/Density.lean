module

public import Erdos673.Elementary
public import Erdos673.DivisorHalfMoment
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

@[expose] public section

open Filter Finset Real
open scoped Topology

namespace Erdos673

/-- Exact count of multiples of `d` in `range Q` when `d ∣ Q` and `0 < d`. -/
lemma card_multiples_range_of_dvd {d Q : ℕ} (hd : 0 < d) (hdQ : d ∣ Q) :
    ((Finset.range Q).filter (d ∣ ·)).card = Q / d := by
  have hbij : (Finset.range Q).filter (d ∣ ·) = (Finset.range (Q / d)).image (d * ·) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hrQ, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      rw [Nat.lt_div_iff_mul_lt' hdQ]
      linarith
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right d k⟩
      rw [Nat.lt_div_iff_mul_lt' hdQ] at hk
      linarith
  rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Finset.card_range]

/-- Periodic counting upper bound: if `B` is periodic modulo `Q > 0`, then the number of
elements in `range b` satisfying `B` is at most `(b / Q + 1)` times the count in `range Q`. -/
lemma periodic_filter_card_le {Q : ℕ} (hQ : 0 < Q) (B : ℕ → Prop) [DecidablePred B]
    (hper : ∀ n, B (n % Q) ↔ B n) (b : ℕ) :
    ((Finset.range b).filter B).card ≤ (b / Q + 1) * ((Finset.range Q).filter B).card := by
  let f : ℕ → ℕ × ℕ := fun n => (n / Q, n % Q)
  have hmaps : ∀ n ∈ (Finset.range b).filter B,
      f n ∈ Finset.range (b / Q + 1) ×ˢ (Finset.range Q).filter B := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt n hQ, (hper n).mpr hn.2⟩
    dsimp only [f]
    have hdiv : n / Q ≤ b / Q := Nat.div_le_div_right hn.1.le
    omega
  have hinj : Set.InjOn f ((Finset.range b).filter B : Set ℕ) := by
    intro x _ y _ hxy
    have h1 : x / Q = y / Q := congrArg Prod.fst hxy
    have h2 : x % Q = y % Q := congrArg Prod.snd hxy
    have hx := Nat.div_add_mod x Q
    have hy := Nat.div_add_mod y Q
    rw [h1, h2] at hx
    linarith
  calc ((Finset.range b).filter B).card
      ≤ (Finset.range (b / Q + 1) ×ˢ (Finset.range Q).filter B).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = (b / Q + 1) * ((Finset.range Q).filter B).card := by
        rw [Finset.card_product, Finset.card_range]

/-- If `P` is a finite set of prime divisors of `n > 0`, then `2 ^ P.card ≤ n.divisors.card`. -/
lemma two_pow_le_divisors_card_of_primes_dvd {n : ℕ} (hn : 0 < n) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ n) : 2 ^ P.card ≤ n.divisors.card := by
  let g : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
  have hmaps : ∀ S ∈ P.powerset, g S ∈ n.divisors := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hn.ne'⟩
    refine Finset.prod_primes_dvd n (fun p hp => (hP p (hS hp)).1.prime) ?_
    intro p hp
    exact (hP p (hS hp)).2
  have hinj : Set.InjOn g (P.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    dsimp only [g] at heq
    ext p
    constructor
    · intro hp1
      have hp_prime : p.Prime := (hP p (hS₁ hp1)).1
      have hpdvd : p ∣ ∏ q ∈ S₂, q := by
        rw [← heq]
        exact Finset.dvd_prod_of_mem id hp1
      obtain ⟨q, hq2, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff id).mp hpdvd
      have hq_prime : q.Prime := (hP q (hS₂ hq2)).1
      have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      rwa [hp_eq_q]
    · intro hp2
      have hp_prime : p.Prime := (hP p (hS₂ hp2)).1
      have hpdvd : p ∣ ∏ q ∈ S₁, q := by
        rw [heq]
        exact Finset.dvd_prod_of_mem id hp2
      obtain ⟨q, hq1, hpq⟩ := (hp_prime.prime.dvd_finsetProd_iff id).mp hpdvd
      have hq_prime : q.Prime := (hP q (hS₁ hq1)).1
      have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      rwa [hp_eq_q]
  calc 2 ^ P.card
      = P.powerset.card := (Finset.card_powerset P).symm
    _ ≤ n.divisors.card := Finset.card_le_card_of_injOn g hmaps hinj

/-- For a finite set `P` of primes, $\varphi(\prod_{p \in P} p) = \prod_{p \in P} (p - 1)$. -/
lemma totient_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).totient = ∏ p ∈ P, (p - 1) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp_not ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ P, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hP' q hq)).mpr (fun h => hp_not (h ▸ hq))
    rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hP']

/-- Ratio of $\varphi(Q)/Q$ for a squarefree product of primes $Q = \prod_{p \in P} p$:
$\frac{\varphi(Q)}{Q} \le \exp(-\sum_{p \in P} 1/p)$. -/
lemma totient_div_prod_primes_le_exp (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ((∏ p ∈ P, p).totient : ℝ) / ((∏ p ∈ P, p : ℕ) : ℝ) ≤
      Real.exp (-∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
  rw [totient_prod_primes P hP, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib,
    ← Finset.sum_neg_distrib, Real.exp_sum]
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp_not ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not]
    have h1 : ((p - 1 : ℕ) : ℝ) / (p : ℝ) ≤ Real.exp (-(1 / (p : ℝ))) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.pos, Nat.cast_one]
      rw [hcast]
      have heq : ((p : ℝ) - 1) / (p : ℝ) = -(1 / (p : ℝ)) + 1 := by
        field_simp [hp_pos.ne']; ring
      rw [heq]
      exact Real.add_one_le_exp (-(1 / (p : ℝ)))
    have hprod_nn : 0 ≤ ∏ q ∈ P, ((q - 1 : ℕ) : ℝ) / (q : ℝ) :=
      Finset.prod_nonneg fun q _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact mul_le_mul h1 (ih hP') hprod_nn (Real.exp_pos _).le

/-- Finite-CRT Chebyshev variance bound for the number of prime divisors in a finite set `P`
among residues `r < Q = ∏_{p ∈ P} p`:
for any threshold `k` with `k < μ = ∑_{p ∈ P} 1/p`,
the number of `r < Q` with at most `k` prime divisors in `P` satisfies
`count * (μ - k)^2 ≤ Q * μ`. -/
lemma chebyshev_prime_divisors_count (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ)
    (hmu : (k : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    let Q := ∏ p ∈ P, p
    let μ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
    (((Finset.range Q).filter fun r => (P.filter (· ∣ r)).card ≤ k).card : ℝ) * (μ - k) ^ 2 ≤
      (Q : ℝ) * μ := by
  intro Q μ
  let X : ℕ → ℝ := fun r => ((P.filter (· ∣ r)).card : ℝ)
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hP p hp).pos
  -- First moment: ∑_{r < Q} X r = Q * μ
  have hfirst : ∑ r ∈ Finset.range Q, X r = (Q : ℝ) * μ := by
    calc ∑ r ∈ Finset.range Q, X r
        = ∑ r ∈ Finset.range Q, ∑ p ∈ P, if p ∣ r then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun r _ => by
            simp only [X, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ p ∈ P, ∑ r ∈ Finset.range Q, if p ∣ r then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ P, ((Q / p : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpQ : p ∣ Q := Finset.dvd_prod_of_mem id hp
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
            card_multiples_range_of_dvd (hP p hp).pos hpQ]
      _ = (Q : ℝ) * μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpQ : p ∣ Q := Finset.dvd_prod_of_mem id hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP p hp).pos
          rw [mul_one_div, eq_div_iff hp_pos.ne']
          exact_mod_cast Nat.div_mul_cancel hpQ
  -- Second moment: ∑_{r < Q} (X r)^2 ≤ Q * (μ^2 + μ)
  have hsecond : ∑ r ∈ Finset.range Q, (X r) ^ 2 ≤ (Q : ℝ) * (μ ^ 2 + μ) := by
    have hexpand : ∀ r : ℕ, (X r) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, if (p ∣ r ∧ q ∣ r) then (1 : ℝ) else 0 := by
      intro r
      have hX : X r = ∑ p ∈ P, if p ∣ r then (1 : ℝ) else 0 := by
        simp only [X, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [sq, hX, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp_all
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hswap : ∀ p ∈ P,
        ∑ r ∈ Finset.range Q, ∑ q ∈ P, (if p ∣ r ∧ q ∣ r then (1 : ℝ) else 0) =
        ∑ q ∈ P, ∑ r ∈ Finset.range Q, (if p ∣ r ∧ q ∣ r then (1 : ℝ) else 0) :=
      fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hswap]
    have hpair : ∀ p ∈ P, ∀ q ∈ P,
        ∑ r ∈ Finset.range Q, (if p ∣ r ∧ q ∣ r then (1 : ℝ) else 0) =
        if p = q then (Q : ℝ) * (1 / (p : ℝ)) else (Q : ℝ) * ((1 / (p : ℝ)) * (1 / (q : ℝ))) := by
      intro p hp q hq
      have hp' := hP p hp
      have hq' := hP q hq
      split_ifs with hpq
      · subst hpq
        have hcond : ∀ r, (p ∣ r ∧ p ∣ r) ↔ p ∣ r := fun _ => and_self_iff
        simp_rw [hcond]
        have hpQ : p ∣ Q := Finset.dvd_prod_of_mem id hp
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_multiples_range_of_dvd hp'.pos hpQ]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.pos
        rw [mul_one_div, eq_div_iff hp_pos.ne']
        exact_mod_cast Nat.div_mul_cancel hpQ
      · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp' hq').mpr hpq
        have hcond : ∀ r, (p ∣ r ∧ q ∣ r) ↔ p * q ∣ r := fun r =>
          ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
           fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
        simp_rw [hcond]
        have hpqQ : p * q ∣ Q :=
          hcop.mul_dvd_of_dvd_of_dvd (Finset.dvd_prod_of_mem id hp) (Finset.dvd_prod_of_mem id hq)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_multiples_range_of_dvd (Nat.mul_pos hp'.pos hq'.pos) hpqQ]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp'.pos
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq'.pos
        have hmul_ne : (p : ℝ) * (q : ℝ) ≠ 0 := (mul_pos hp_pos hq_pos).ne'
        rw [show (Q : ℝ) * (1 / (p : ℝ) * (1 / (q : ℝ))) = (Q : ℝ) / ((p : ℝ) * (q : ℝ)) by ring,
          eq_div_iff hmul_ne]
        exact_mod_cast Nat.div_mul_cancel hpqQ
    rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hpair p hp q hq]
    have hle_sum :
        ∑ p ∈ P, ∑ q ∈ P,
          (if p = q then (Q : ℝ) * (1 / (p : ℝ)) else (Q : ℝ) * (1 / (p : ℝ) * (1 / (q : ℝ)))) ≤
        ∑ p ∈ P, ∑ q ∈ P,
          ((Q : ℝ) * (1 / (p : ℝ) * (1 / (q : ℝ))) + if p = q then (Q : ℝ) * (1 / (p : ℝ)) else 0) := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
      split_ifs
      · have : 0 ≤ (Q : ℝ) * (1 / (p : ℝ) * (1 / (q : ℝ))) := by positivity
        linarith
      · linarith
    refine hle_sum.trans (le_of_eq ?_)
    have hdiag : ∑ p ∈ P, ∑ q ∈ P, (if p = q then (Q : ℝ) * (1 / (p : ℝ)) else 0) = (Q : ℝ) * μ := by
      have h1 : ∀ p ∈ P, ∑ q ∈ P, (if p = q then (Q : ℝ) * (1 / (p : ℝ)) else 0) =
          (Q : ℝ) * (1 / (p : ℝ)) := fun p hp => by simp [hp]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hsq_sum : ∑ p ∈ P, ∑ q ∈ P, (Q : ℝ) * (1 / (p : ℝ) * (1 / (q : ℝ))) = (Q : ℝ) * μ ^ 2 := by
      have h1 : ∀ p ∈ P, ∑ q ∈ P, (Q : ℝ) * (1 / (p : ℝ) * (1 / (q : ℝ))) =
          ((Q : ℝ) * (1 / (p : ℝ))) * μ := fun p _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    simp_rw [Finset.sum_add_distrib]
    rw [hsq_sum, hdiag]
    ring
  -- Variance: ∑_{r < Q} (X r - μ)^2 ≤ Q * μ
  have hvar : ∑ r ∈ Finset.range Q, (X r - μ) ^ 2 ≤ (Q : ℝ) * μ := by
    have hexp : ∑ r ∈ Finset.range Q, (X r - μ) ^ 2 =
        (∑ r ∈ Finset.range Q, (X r) ^ 2) - 2 * μ * (∑ r ∈ Finset.range Q, X r) +
          (Q : ℝ) * μ ^ 2 := by
      have hterm : ∀ r : ℕ, (X r - μ) ^ 2 = (X r) ^ 2 - 2 * μ * X r + μ ^ 2 := fun r => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hexp, hfirst]
    linarith
  -- Chebyshev inequality
  have hcheb :
      (((Finset.range Q).filter fun r => (P.filter (· ∣ r)).card ≤ k).card : ℝ) * (μ - k) ^ 2 ≤
      ∑ r ∈ Finset.range Q, (X r - μ) ^ 2 := by
    calc (((Finset.range Q).filter fun r => (P.filter (· ∣ r)).card ≤ k).card : ℝ) * (μ - k) ^ 2
        = ∑ _r ∈ (Finset.range Q).filter (fun r => (P.filter (· ∣ r)).card ≤ k), (μ - k) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ (Finset.range Q).filter (fun r => (P.filter (· ∣ r)).card ≤ k), (X r - μ) ^ 2 := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrk : X r ≤ (k : ℝ) := by
            dsimp only [X]; exact_mod_cast (Finset.mem_filter.mp hr).2
          have hle : μ - (k : ℝ) ≤ μ - X r := by linarith
          have hnn : 0 ≤ μ - (k : ℝ) := by linarith
          calc (μ - (k : ℝ)) ^ 2 ≤ (μ - X r) ^ 2 := pow_le_pow_left₀ hnn hle 2
            _ = (X r - μ) ^ 2 := by ring
      _ ≤ ∑ r ∈ Finset.range Q, (X r - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  exact hcheb.trans hvar

/--
Erdős Problem #673, Part (i) (`JSP-000547`):
For every real $C$, the set of natural numbers $n$ with $G(n) > C$ has natural density $1$.
-/
theorem erdos_673.parts.i : ∀ C : ℝ, HasDensity {n : ℕ | C < G n} 1 := by
  intro C
  unfold HasDensity partialDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose finite set of primes P₁ with ∑_{p ∈ P₁} 1/p > log(4/ε), so φ(Q₁)/Q₁ < ε/4
  obtain ⟨P₁, hP₁, hsum₁⟩ := exists_finset_primes_sum_inv_gt (Real.log (4 / ε) + 1)
  set Q₁ := ∏ p ∈ P₁, p
  have hQ₁_pos : 0 < Q₁ := Finset.prod_pos fun p hp => (hP₁ p hp).pos
  have htot₁ : (Q₁.totient : ℝ) / (Q₁ : ℝ) < ε / 4 := by
    have h1 := totient_div_prod_primes_le_exp P₁ hP₁
    have h2 : Real.exp (-∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) < Real.exp (-Real.log (4 / ε)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h3 : Real.exp (-Real.log (4 / ε)) = ε / 4 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  set M := P₁.sup id + 1
  -- Step 2: Choose k with 2 * M * C < 2^k, then finite set of primes P₂ with μ/(μ-k)^2 < ε/4
  set k := Nat.ceil (max 0 (2 * (M : ℝ) * C)) + 1
  have h2k_gt : 2 * (M : ℝ) * C < (2 : ℝ) ^ k := by
    have h1 : 2 * (M : ℝ) * C ≤ (Nat.ceil (max 0 (2 * (M : ℝ) * C)) : ℝ) :=
      (le_max_right 0 _).trans (Nat.le_ceil _)
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2' : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast h2
    have hk_cast : (k : ℝ) = (Nat.ceil (max 0 (2 * (M : ℝ) * C)) : ℝ) + 1 := by
      dsimp only [k]; push_cast; rfl
    linarith
  obtain ⟨P₂, hP₂, hsum₂⟩ := exists_finset_primes_sum_inv_gt (2 * (k : ℝ) + 16 / ε + 1)
  set Q₂ := ∏ p ∈ P₂, p
  set μ := ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)
  have hQ₂_pos : 0 < Q₂ := Finset.prod_pos fun p hp => (hP₂ p hp).pos
  have hmu_gt_k : (k : ℝ) < μ := by
    have : 0 < 16 / ε := by positivity
    linarith
  have hcheb_frac :
      (((Finset.range Q₂).filter fun r => (P₂.filter (· ∣ r)).card ≤ k).card : ℝ) / (Q₂ : ℝ) <
      ε / 4 := by
    have hch := chebyshev_prime_divisors_count P₂ hP₂ k hmu_gt_k
    have hQ₂_pos_r : (0 : ℝ) < (Q₂ : ℝ) := by exact_mod_cast hQ₂_pos
    have hdiff_pos : 0 < μ - (k : ℝ) := by linarith
    have hdiff_ge : μ / 2 ≤ μ - (k : ℝ) := by
      have : 0 < 16 / ε := by positivity
      linarith
    have hdiv_le :
        (((Finset.range Q₂).filter fun r => (P₂.filter (· ∣ r)).card ≤ k).card : ℝ) / (Q₂ : ℝ) ≤
        μ / (μ - (k : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ hQ₂_pos_r (sq_pos_of_pos hdiff_pos)]
      linarith
    have hmu_div : μ / (μ - (k : ℝ)) ^ 2 < ε / 4 := by
      have hsq : (μ / 2) ^ 2 ≤ (μ - (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hdiff_ge 2
      have h4mu : μ / (μ - (k : ℝ)) ^ 2 ≤ 4 / μ := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hdiff_pos) (by linarith)]
        nlinarith
      have h4lt : 4 / μ < ε / 4 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        have hmu16 : 16 / ε < μ := by
          have : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
          linarith
        have := mul_lt_mul_of_pos_left hmu16 hε
        have heq : ε * (16 / ε) = 16 := by field_simp [hε.ne']
        linarith
      linarith
    linarith
  -- Step 3: Every n ≥ 1 with G n ≤ C either is coprime to Q₁ or has ≤ k prime divisors in P₂
  have hbad_cover : ∀ n : ℕ, 1 ≤ n → ¬ (C < G n) →
      Nat.Coprime n Q₁ ∨ (P₂.filter (· ∣ n)).card ≤ k := by
    intro n hn1 hle
    push Not at hle
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hncop, hgt_k⟩
    -- Since ¬ Coprime n Q₁, some prime p ∣ gcd(n, Q₁), so p ∈ P₁ and p ∣ n
    have hgcd_ne : Nat.gcd n Q₁ ≠ 1 := hncop
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hgcd_ne
    have hpn : p ∣ n := hpgcd.trans (Nat.gcd_dvd_left n Q₁)
    have hpQ₁ : p ∣ Q₁ := hpgcd.trans (Nat.gcd_dvd_right n Q₁)
    obtain ⟨q, hqP₁, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpQ₁
    have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hp (hP₁ q hqP₁)).mp hpq
    have hpP₁ : p ∈ P₁ := hp_eq_q ▸ hqP₁
    have hp_le_M : p ≤ M := by
      have := Finset.le_sup (f := id) hpP₁
      dsimp only [id] at this
      omega
    -- By Tao's inequality + τ(n) ≤ 2 τ(n/p) + τ(n) ≥ 2^((P₂.filter (· ∣ n)).card) > 2^k > 2 M C
    have htao := (erdos_673.variants.tao n p (by omega) hp.one_lt hpn).1
    have htau2 := divisors_card_le_two_mul_div_prime hp hpn
    have hpow := two_pow_le_divisors_card_of_primes_dvd (by omega : 0 < n)
      (P := P₂.filter (· ∣ n)) fun r hr => by
        rw [Finset.mem_filter] at hr
        exact ⟨hP₂ r hr.1, hr.2⟩
    have h2k_le : 2 ^ k ≤ n.divisors.card :=
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : k ≤ (P₂.filter (· ∣ n)).card)).trans hpow
    have h2k_le_r : (2 : ℝ) ^ k ≤ (n.divisors.card : ℝ) := by exact_mod_cast h2k_le
    have htau2_r : (n.divisors.card : ℝ) ≤ 2 * ((n / p).divisors.card : ℝ) := by exact_mod_cast htau2
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_le_M_r : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp_le_M
    have hG_gt : C < G n := by
      by_cases hC0 : C ≤ 0
      · have hpos_div : 0 < ((n / p).divisors.card : ℝ) / (p : ℝ) := by
          have : 0 < (2 : ℝ) ^ k := by positivity
          have : 0 < ((n / p).divisors.card : ℝ) := by linarith
          exact div_pos this hp_pos_r
        linarith
      · push Not at hC0
        have hstep1 : 2 * (p : ℝ) * C ≤ 2 * (M : ℝ) * C := by nlinarith
        have hstep2 : (p : ℝ) * C < ((n / p).divisors.card : ℝ) := by linarith
        have hstep3 : C < ((n / p).divisors.card : ℝ) / (p : ℝ) := by
          rw [lt_div_iff₀ hp_pos_r]; linarith
        linarith
    linarith
  -- Step 4: Bound the bad count in range b for large b
  set N₀ : ℕ := max 1 (Nat.ceil (6 * ((Q₁ : ℝ) + (Q₂ : ℝ) + 1) / ε) + 1)
  refine ⟨N₀, fun b hb => ?_⟩
  have hb_pos : 0 < b := lt_of_lt_of_le (by omega : 0 < 1) ((le_max_left _ _).trans hb)
  have hb_pos_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  -- Rewrite partialDensity in terms of Finset.range b
  have hden : ((Set.univ ∩ Set.Iio b).ncard : ℝ) = (b : ℝ) := by
    rw [Set.univ_inter]
    have hIio : Set.Iio b = (Finset.range b : Set ℕ) := by ext x; simp
    rw [hIio, Set.ncard_coe_finset, Finset.card_range]
  have hnum : ((({n : ℕ | C < G n} ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) =
      (((Finset.range b).filter fun n => C < G n).card : ℝ) := by
    rw [Set.inter_univ]
    have heq : ({n : ℕ | C < G n} ∩ Set.Iio b) =
        (((Finset.range b).filter fun n => C < G n) : Set ℕ) := by
      ext x; simp [and_comm]
    rw [heq, Set.ncard_coe_finset]
  rw [hden, hnum]
  -- Complement bound: (b - good) = bad ≤ 1 + bad1 + bad2
  have hgood_add_bad :
      ((Finset.range b).filter fun n => C < G n).card +
      ((Finset.range b).filter fun n => ¬ C < G n).card = b := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.range b) (fun n => C < G n) (fun _ => 1)
    simpa using hsum
  have hbad_sub :
      (Finset.range b).filter (fun n => ¬ C < G n) ⊆
      ({0} : Finset ℕ) ∪
      ((Finset.range b).filter fun n => Nat.Coprime n Q₁) ∪
      ((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range]
    by_cases hn0 : n = 0
    · left; left; exact hn0
    · rcases hbad_cover n (by omega) hn.2 with h1 | h2
      · left; right; exact ⟨hn.1, h1⟩
      · right; exact ⟨hn.1, h2⟩
  have hbad_card :
      ((Finset.range b).filter fun n => ¬ C < G n).card ≤
      1 + ((Finset.range b).filter fun n => Nat.Coprime n Q₁).card +
          ((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k).card := by
    calc ((Finset.range b).filter fun n => ¬ C < G n).card
        ≤ (({0} : Finset ℕ) ∪
            ((Finset.range b).filter fun n => Nat.Coprime n Q₁) ∪
            ((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k)).card :=
          Finset.card_le_card hbad_sub
      _ ≤ (({0} : Finset ℕ) ∪ ((Finset.range b).filter fun n => Nat.Coprime n Q₁)).card +
            ((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k).card :=
          Finset.card_union_le _ _
      _ ≤ ({0} : Finset ℕ).card + ((Finset.range b).filter fun n => Nat.Coprime n Q₁).card +
            ((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k).card := by
          gcongr; exact Finset.card_union_le _ _
      _ = 1 + ((Finset.range b).filter fun n => Nat.Coprime n Q₁).card +
            ((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k).card := by
          simp
  -- Periodic bounds on bad1 and bad2
  have hper1 : ∀ n, Nat.Coprime (n % Q₁) Q₁ ↔ Nat.Coprime n Q₁ := fun n => by
    rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
  have hbad1_le := periodic_filter_card_le hQ₁_pos (fun n => Nat.Coprime n Q₁) hper1 b
  have htot1_card : ((Finset.range Q₁).filter fun n => Nat.Coprime n Q₁).card = Q₁.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext r; simp only [Finset.mem_filter, Nat.coprime_comm]
  rw [htot1_card] at hbad1_le
  have hper2 : ∀ n, (P₂.filter (· ∣ n % Q₂)).card ≤ k ↔ (P₂.filter (· ∣ n)).card ≤ k := by
    intro n
    have hfilt : P₂.filter (· ∣ n % Q₂) = P₂.filter (· ∣ n) := by
      ext p
      simp only [Finset.mem_filter]
      refine and_congr_right fun hp => ?_
      have hpQ₂ : p ∣ Q₂ := Finset.dvd_prod_of_mem id hp
      exact Nat.dvd_mod_iff hpQ₂
    rw [hfilt]
  have hbad2_le := periodic_filter_card_le hQ₂_pos
    (fun n => (P₂.filter (· ∣ n)).card ≤ k) hper2 b
  -- Convert to reals and divide by b
  have hbad1_r : (((Finset.range b).filter fun n => Nat.Coprime n Q₁).card : ℝ) / (b : ℝ) ≤
      (Q₁.totient : ℝ) / (Q₁ : ℝ) + (Q₁ : ℝ) / (b : ℝ) := by
    have h1 : (((Finset.range b).filter fun n => Nat.Coprime n Q₁).card : ℝ) ≤
        ((b / Q₁ : ℕ) : ℝ) * (Q₁.totient : ℝ) + (Q₁.totient : ℝ) := by
      have : (((Finset.range b).filter fun n => Nat.Coprime n Q₁).card : ℝ) ≤
          (((b / Q₁ + 1) * Q₁.totient : ℕ) : ℝ) := by exact_mod_cast hbad1_le
      push_cast at this; linarith
    have hdiv : ((b / Q₁ : ℕ) : ℝ) ≤ (b : ℝ) / (Q₁ : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hQ₁_pos)]
      exact_mod_cast Nat.div_mul_le_self b Q₁
    have htot_le : (Q₁.totient : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast Nat.totient_le Q₁
    have hnum_le : (((Finset.range b).filter fun n => Nat.Coprime n Q₁).card : ℝ) ≤
        ((b : ℝ) / (Q₁ : ℝ)) * (Q₁.totient : ℝ) + (Q₁ : ℝ) := by
      have := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg Q₁.totient)
      linarith
    rw [div_le_iff₀ hb_pos_r]
    have heq : ((Q₁.totient : ℝ) / (Q₁ : ℝ) + (Q₁ : ℝ) / (b : ℝ)) * (b : ℝ) =
        ((b : ℝ) / (Q₁ : ℝ)) * (Q₁.totient : ℝ) + (Q₁ : ℝ) := by
      field_simp [hb_pos_r.ne', (by exact_mod_cast hQ₁_pos : (0 : ℝ) < Q₁).ne']
    linarith
  set c₂ := ((Finset.range Q₂).filter fun r => (P₂.filter (· ∣ r)).card ≤ k).card
  have hc₂_le : (c₂ : ℝ) ≤ (Q₂ : ℝ) := by
    have : c₂ ≤ Q₂ := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hbad2_r :
      (((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k).card : ℝ) / (b : ℝ) ≤
      (c₂ : ℝ) / (Q₂ : ℝ) + (Q₂ : ℝ) / (b : ℝ) := by
    have h1 : (((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k).card : ℝ) ≤
        ((b / Q₂ : ℕ) : ℝ) * (c₂ : ℝ) + (c₂ : ℝ) := by
      have : (((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k).card : ℝ) ≤
          (((b / Q₂ + 1) * c₂ : ℕ) : ℝ) := by exact_mod_cast hbad2_le
      push_cast at this; linarith
    have hdiv : ((b / Q₂ : ℕ) : ℝ) ≤ (b : ℝ) / (Q₂ : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hQ₂_pos)]
      exact_mod_cast Nat.div_mul_le_self b Q₂
    have hnum_le :
        (((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k).card : ℝ) ≤
        ((b : ℝ) / (Q₂ : ℝ)) * (c₂ : ℝ) + (Q₂ : ℝ) := by
      have := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg c₂)
      linarith
    rw [div_le_iff₀ hb_pos_r]
    have heq : ((c₂ : ℝ) / (Q₂ : ℝ) + (Q₂ : ℝ) / (b : ℝ)) * (b : ℝ) =
        ((b : ℝ) / (Q₂ : ℝ)) * (c₂ : ℝ) + (Q₂ : ℝ) := by
      field_simp [hb_pos_r.ne', (by exact_mod_cast hQ₂_pos : (0 : ℝ) < Q₂).ne']
    linarith
  have htail_lt : ((Q₁ : ℝ) + (Q₂ : ℝ) + 1) / (b : ℝ) < ε / 2 := by
    have hb_gt : 6 * ((Q₁ : ℝ) + (Q₂ : ℝ) + 1) / ε < (b : ℝ) := by
      have h1 : 6 * ((Q₁ : ℝ) + (Q₂ : ℝ) + 1) / ε ≤
          (Nat.ceil (6 * ((Q₁ : ℝ) + (Q₂ : ℝ) + 1) / ε) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (6 * ((Q₁ : ℝ) + (Q₂ : ℝ) + 1) / ε) + 1 ≤ b :=
        le_trans (le_max_right _ _) hb
      have h2' : (Nat.ceil (6 * ((Q₁ : ℝ) + (Q₂ : ℝ) + 1) / ε) : ℝ) + 1 ≤ (b : ℝ) := by
        exact_mod_cast h2
      linarith
    rw [div_lt_iff₀ hb_pos_r]
    have := mul_lt_mul_of_pos_left hb_gt (by linarith : 0 < ε / 2)
    have heq : ε / 2 * (6 * ((Q₁ : ℝ) + (Q₂ : ℝ) + 1) / ε) = 3 * ((Q₁ : ℝ) + (Q₂ : ℝ) + 1) := by
      field_simp [hε.ne']; ring
    have hpos_num : 0 < (Q₁ : ℝ) + (Q₂ : ℝ) + 1 := by positivity
    linarith
  have hbad_frac : (((Finset.range b).filter fun n => ¬ C < G n).card : ℝ) / (b : ℝ) < ε := by
    have hbad_r : (((Finset.range b).filter fun n => ¬ C < G n).card : ℝ) ≤
        1 + (((Finset.range b).filter fun n => Nat.Coprime n Q₁).card : ℝ) +
            (((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k).card : ℝ) := by
      exact_mod_cast hbad_card
    have hdiv_r : (((Finset.range b).filter fun n => ¬ C < G n).card : ℝ) / (b : ℝ) ≤
        1 / (b : ℝ) +
        (((Finset.range b).filter fun n => Nat.Coprime n Q₁).card : ℝ) / (b : ℝ) +
        (((Finset.range b).filter fun n => (P₂.filter (· ∣ n)).card ≤ k).card : ℝ) / (b : ℝ) := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hbad_r hb_pos_r.le
    have hsum_eq : 1 / (b : ℝ) + (Q₁ : ℝ) / (b : ℝ) + (Q₂ : ℝ) / (b : ℝ) =
        ((Q₁ : ℝ) + (Q₂ : ℝ) + 1) / (b : ℝ) := by ring
    linarith [hdiv_r, hbad1_r, hbad2_r, htot₁, hcheb_frac, htail_lt, hsum_eq]
  have hgood_eq :
      (((Finset.range b).filter fun n => C < G n).card : ℝ) / (b : ℝ) - 1 =
      -((((Finset.range b).filter fun n => ¬ C < G n).card : ℝ) / (b : ℝ)) := by
    have hadd_r : (((Finset.range b).filter fun n => C < G n).card : ℝ) +
        (((Finset.range b).filter fun n => ¬ C < G n).card : ℝ) = (b : ℝ) := by
      exact_mod_cast hgood_add_bad
    field_simp [hb_pos_r.ne']
    linarith
  rw [Real.dist_eq, hgood_eq, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hb_pos_r.le)]
  exact hbad_frac

end Erdos673
