module

public import Erdos673.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset Real

namespace Erdos673

lemma divisors_pred_finite {n : ℕ} (hn : 0 < n) : (Set.ofPred (· ∣ n)).Finite :=
  (Set.finite_Iic n).subset fun _ hd => Nat.le_of_dvd hn hd

lemma divisors_pred_card {n : ℕ} (hn : 0 < n) :
    (divisors_pred_finite hn).toFinset.card = n.divisors.card := by
  congr 1
  ext d
  simp [hn.ne']

lemma nth_dvd_pos {n k : ℕ} (hn : 0 < n) (hk : k < n.divisors.card) :
    0 < Nat.nth (· ∣ n) k := by
  have hf := divisors_pred_finite hn
  have hcard := divisors_pred_card hn
  have hdvd : Nat.nth (· ∣ n) k ∣ n := Nat.nth_mem_of_lt_card hf (by omega)
  exact Nat.pos_of_dvd_of_pos hdvd hn

lemma nth_dvd_strictMono {n : ℕ} (hn : 0 < n) {i j : ℕ} (hij : i < j)
    (hj : j < n.divisors.card) : Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) j := by
  have hf := divisors_pred_finite hn
  have hcard := divisors_pred_card hn
  exact Nat.nth_lt_nth_of_lt_card hf hij (by omega)

lemma nth_dvd_zero {n : ℕ} (hn : 0 < n) : Nat.nth (· ∣ n) 0 = 1 := by
  have h0 : Nat.count (· ∣ n) 1 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    simp [hn.ne']
  simpa [h0] using Nat.nth_count (p := (· ∣ n)) (one_dvd n)

lemma nth_dvd_last {n : ℕ} (hn : 0 < n) : Nat.nth (· ∣ n) (n.divisors.card - 1) = n := by
  have hf := divisors_pred_finite hn
  have hcard := divisors_pred_card hn
  have hlt : Nat.count (· ∣ n) n < n.divisors.card := by
    simpa [hcard] using Nat.count_lt_card hf (dvd_refl n)
  have hle : n.divisors.card - 1 ≤ Nat.count (· ∣ n) n := by
    have hcount_eq : Nat.count (· ∣ n) (n + 1) = n.divisors.card := by
      rw [Nat.count_eq_card_filter_range]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨hd, hdn⟩
        exact ⟨hdn, hn.ne'⟩
      · rintro ⟨hdn, -⟩
        exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hdn), hdn⟩
    rw [Nat.count_succ] at hcount_eq
    simp only [dvd_refl, ↓reduceIte] at hcount_eq
    omega
  have hc : Nat.count (· ∣ n) n = n.divisors.card - 1 := by omega
  simpa [hc] using Nat.nth_count (p := (· ∣ n)) (dvd_refl n)

lemma G_nonneg (n : ℕ) : 0 ≤ G n := by
  unfold G
  exact Finset.sum_nonneg fun i _ => by positivity

lemma G_le_divisors_card (n : ℕ) : G n ≤ n.divisors.card := by
  by_cases hn : n = 0
  · subst hn
    simp [G]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  unfold G
  have hterm : ∀ i : Fin (n.divisors.card - 1),
      (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) ((i : ℕ) + 1) ≤ 1 := fun i => by
    have h0 : (0 : ℝ) < Nat.nth (· ∣ n) ((i : ℕ) + 1) := by
      exact_mod_cast nth_dvd_pos hn' (by have := i.2; omega)
    rw [div_le_one h0]
    exact_mod_cast (nth_dvd_strictMono hn' (Nat.lt_succ_self _) (by have := i.2; omega)).le
  calc ∑ i : Fin (n.divisors.card - 1),
        (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) ((i : ℕ) + 1)
      ≤ ∑ _i : Fin (n.divisors.card - 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
    _ = ((n.divisors.card - 1 : ℕ) : ℝ) := by simp
    _ ≤ n.divisors.card := by exact_mod_cast Nat.sub_le _ _

/--
Tao's inequality: for any divisor $m \mid n$ with $m > 1$,
$\frac{\tau(n/m)}{m} \leq G(n) \leq \tau(n)$.
-/
theorem erdos_673.variants.tao (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ G n ∧ G n ≤ n.divisors.card := by
  refine ⟨?_, G_le_divisors_card n⟩
  unfold G
  have hf := divisors_pred_finite hn
  have hcard := divisors_pred_card hn
  have hnonneg : ∀ i : Fin (n.divisors.card - 1),
      0 ≤ (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) ((i : ℕ) + 1) := fun i => by positivity
  have hK : 0 < n.divisors.card - 1 := by
    have h1 := Nat.count_strict_mono (p := (· ∣ n)) (one_dvd n)
      (lt_of_lt_of_le hm (Nat.le_of_dvd hn hmn))
    have h2 := Nat.count_lt_card hf (dvd_refl n)
    omega
  have key : ∀ d ∈ (n / m).divisors, d ∣ n ∧ Nat.count (· ∣ n) d < n.divisors.card - 1 ∧
      (1 : ℝ) / m ≤ (d : ℝ) / Nat.nth (· ∣ n) (Nat.count (· ∣ n) d + 1) := by
    intro d hd
    have hd' : d ∣ n / m := Nat.dvd_of_mem_divisors hd
    have hdn : d ∣ n := hd'.trans (Nat.div_dvd_of_dvd hmn)
    have hmd : m * d ∣ n := Nat.mul_dvd_of_dvd_div hmn hd'
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    have hc := Nat.count_strict_mono (p := (· ∣ n)) hdn (show d < m * d by nlinarith)
    have hc' := Nat.count_lt_card hf hmd
    have hnext : Nat.nth (· ∣ n) (Nat.count (· ∣ n) d + 1) ≤ m * d := by
      have := Nat.nth_le_nth_of_lt_card hf (Nat.succ_le_of_lt hc) hc'
      rwa [Nat.nth_count (p := (· ∣ n)) hmd] at this
    have hnext' : (Nat.nth (· ∣ n) (Nat.count (· ∣ n) d + 1) : ℝ) ≤ (m : ℝ) * d := by
      exact_mod_cast hnext
    have hnextpos : (0 : ℝ) < Nat.nth (· ∣ n) (Nat.count (· ∣ n) d + 1) := by
      exact_mod_cast nth_dvd_pos hn (by omega)
    refine ⟨hdn, by omega, ?_⟩
    rw [div_le_div_iff₀ (by positivity) hnextpos]
    linarith [mul_comm (m : ℝ) d]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → Fin (n.divisors.card - 1),
      ∀ d ∈ (n / m).divisors, (φ d : ℕ) = Nat.count (· ∣ n) d :=
    ⟨fun d => if h : Nat.count (· ∣ n) d < n.divisors.card - 1 then ⟨Nat.count (· ∣ n) d, h⟩
      else ⟨0, hK⟩, fun d hd => by simp [(key d hd).2.1]⟩
  have hinj : Set.InjOn φ ((n / m).divisors : Set ℕ) := fun d hd d' hd' h => by
    have h' := congrArg Fin.val h
    rw [hφ d hd, hφ d' hd'] at h'
    exact Nat.count_injective (key d hd).1 (key d' hd').1 h'
  calc ((n / m).divisors.card : ℝ) / m = ∑ _d ∈ (n / m).divisors, (1 : ℝ) / m := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ d ∈ (n / m).divisors,
          (Nat.nth (· ∣ n) (φ d) : ℝ) / Nat.nth (· ∣ n) ((φ d : ℕ) + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [hφ d hd, Nat.nth_count (p := (· ∣ n)) (key d hd).1]
        exact (key d hd).2.2
    _ = ∑ i ∈ (n / m).divisors.image φ,
          (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) ((i : ℕ) + 1) :=
        (Finset.sum_image (f := fun i : Fin (n.divisors.card - 1) =>
          (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) ((i : ℕ) + 1)) hinj).symm
    _ ≤ ∑ i : Fin (n.divisors.card - 1),
          (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) ((i : ℕ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hnonneg i

/--
Telescoping log lower bound: for every positive integer $n$,
$$\tau(n) - 1 - \log n \le G(n).$$
Proof: apply $1 + \log x \le x$ to each term $x = d_i / d_{i+1}$ and telescope
$\sum (\log d_i - \log d_{i+1}) = \log 1 - \log n = -\log n$.
-/
lemma G_ge_divisors_sub_one_sub_log {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) - 1 - Real.log n ≤ G n := by
  have hcard_pos : 1 ≤ n.divisors.card := by
    have : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩
    exact Finset.card_pos.mpr ⟨1, this⟩
  set k := n.divisors.card - 1 with hk_def
  have hterm : ∀ i : Fin k,
      1 + Real.log (Nat.nth (· ∣ n) i : ℝ) - Real.log (Nat.nth (· ∣ n) ((i : ℕ) + 1) : ℝ) ≤
        (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) ((i : ℕ) + 1) := by
    intro i
    have hi_pos : (0 : ℝ) < Nat.nth (· ∣ n) i := by
      exact_mod_cast nth_dvd_pos hn (by omega)
    have hi1_pos : (0 : ℝ) < Nat.nth (· ∣ n) ((i : ℕ) + 1) := by
      exact_mod_cast nth_dvd_pos hn (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hi_pos hi1_pos)
    rw [Real.log_div hi_pos.ne' hi1_pos.ne'] at hlog
    linarith
  have hsum : (∑ i : Fin k,
      (1 + Real.log (Nat.nth (· ∣ n) i : ℝ) - Real.log (Nat.nth (· ∣ n) ((i : ℕ) + 1) : ℝ)))
      ≤ G n := by
    unfold G
    exact Finset.sum_le_sum fun i _ => hterm i
  have htele : ∑ i ∈ Finset.range k,
      (Real.log (Nat.nth (· ∣ n) i : ℝ) - Real.log (Nat.nth (· ∣ n) (i + 1) : ℝ)) =
      Real.log (Nat.nth (· ∣ n) 0 : ℝ) - Real.log (Nat.nth (· ∣ n) k : ℝ) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hfin : ∑ i : Fin k,
      (1 + Real.log (Nat.nth (· ∣ n) i : ℝ) - Real.log (Nat.nth (· ∣ n) ((i : ℕ) + 1) : ℝ)) =
      (k : ℝ) + Real.log (Nat.nth (· ∣ n) 0 : ℝ) - Real.log (Nat.nth (· ∣ n) k : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      1 + Real.log (Nat.nth (· ∣ n) i : ℝ) - Real.log (Nat.nth (· ∣ n) (i + 1) : ℝ))]
    have hsplit : ∑ i ∈ Finset.range k,
        (1 + Real.log (Nat.nth (· ∣ n) i : ℝ) - Real.log (Nat.nth (· ∣ n) (i + 1) : ℝ)) =
        (∑ _i ∈ Finset.range k, (1 : ℝ)) +
        ∑ i ∈ Finset.range k,
          (Real.log (Nat.nth (· ∣ n) i : ℝ) - Real.log (Nat.nth (· ∣ n) (i + 1) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, htele]
    ring
  rw [hfin, nth_dvd_zero hn, nth_dvd_last hn] at hsum
  simp only [Nat.cast_one, Real.log_one, add_zero] at hsum
  have hk_cast : (k : ℝ) = (n.divisors.card : ℝ) - 1 := by
    rw [hk_def, Nat.cast_sub hcard_pos, Nat.cast_one]
  linarith

/-- If a prime $p$ divides $n$, then $\tau(n) \le 2\,\tau(n / p)$. -/
lemma divisors_card_le_two_mul_div_prime {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    n.divisors.card ≤ 2 * (n / p).divisors.card := by
  by_cases hn : n = 0
  · subst hn; simp
  have hnp0 : n / p ≠ 0 := by
    intro h
    have hle : n < p := (Nat.div_eq_zero_iff_lt hp.pos).mp h
    exact hn (Nat.eq_zero_of_dvd_of_lt hpn hle)
  have hsub : n.divisors ⊆ (n / p).divisors ∪ (n / p).divisors.image (p * ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_union]
    by_cases hpd : p ∣ d
    · right
      rw [Finset.mem_image]
      obtain ⟨k, rfl⟩ := hpd
      refine ⟨k, Nat.mem_divisors.mpr ⟨?_, hnp0⟩, rfl⟩
      have hmul : p * k ∣ p * (n / p) := by rw [Nat.mul_div_cancel' hpn]; exact hd.1
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
    · left
      rw [Nat.mem_divisors]
      refine ⟨?_, hnp0⟩
      have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hd' : d ∣ p * (n / p) := by rw [Nat.mul_div_cancel' hpn]; exact hd.1
      exact hcop.dvd_of_dvd_mul_left hd'
  calc n.divisors.card
      ≤ ((n / p).divisors ∪ (n / p).divisors.image (p * ·)).card := Finset.card_le_card hsub
    _ ≤ (n / p).divisors.card + ((n / p).divisors.image (p * ·)).card := Finset.card_union_le _ _
    _ ≤ (n / p).divisors.card + (n / p).divisors.card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * (n / p).divisors.card := by ring

end Erdos673
