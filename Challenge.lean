module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Formal Statement: JSP-000547 / Erdős Problem #673

Self-contained Mathlib-only formal statement matching
`google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/673.lean`
and `FormalConjecturesForMathlib/Data/Set/Density.lean`.
-/

@[expose] public section

open Filter Asymptotics Real
open scoped Topology

namespace Erdos673

/-- Partial natural density of `S` relative to `A` inside `Set.Iio b`. -/
noncomputable abbrev partialDensity (S : Set ℕ) (A : Set ℕ := Set.univ) (b : ℕ) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

/-- Natural density of `S` relative to `A`. -/
def HasDensity (S : Set ℕ) (α : ℝ) (A : Set ℕ := Set.univ) : Prop :=
  Tendsto (fun (b : ℕ) => partialDensity S A b) atTop (𝓝 α)

/-- If $1 = d_1 < \cdots < d_{\tau(n)} = n$ are the divisors of $n$ (here `Nat.nth (· ∣ n) i` is
$d_{i+1}$), then
$$G(n) = \sum_{1 \leq i < \tau(n)} \frac{d_i}{d_{i+1}}.$$ -/
noncomputable def G (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)

/--
Erdős Problem #673, Part (i) (`JSP-000547`):
For every real $C$, the set of natural numbers $n$ with $G(n) > C$ has natural density $1$.
-/
theorem erdos_673.parts.i : ∀ C : ℝ, HasDensity {n : ℕ | C < G n} 1 := by
  sorry

/--
Erdős Problem #673, Part (ii) (`JSP-000547`):
$\sum_{n=1}^X G(n) \sim X \log X$ as $X \to \infty$.
-/
theorem erdos_673.parts.ii :
    (fun X : ℕ ↦ ∑ n ∈ Finset.Icc 1 X, G n) ~[atTop] fun X : ℕ ↦ (X : ℝ) * log X := by
  sorry

/--
Erdős Problem #673, average variant (`JSP-000547`):
$\frac{1}{X} \sum_{n=1}^X G(n) \to \infty$ as $X \to \infty$.
-/
theorem erdos_673.variants.average :
    Tendsto (fun X : ℕ ↦ (∑ n ∈ Finset.Icc 1 X, G n) / X) atTop atTop := by
  sorry

/--
Tao's inequality: for any divisor $m \mid n$ with $m > 1$,
$\frac{\tau(n/m)}{m} \leq G(n) \leq \tau(n)$.
-/
theorem erdos_673.variants.tao (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ G n ∧ G n ≤ n.divisors.card := by
  sorry

/--
Bundled complete resolution of Erdős Problem #673 (`JSP-000547`):
both Part (i) ($G(n) \to \infty$ for almost all $n$), Part (ii)
($\sum_{n \le X} G(n) \sim X \log X$), and the average divergence.
-/
theorem erdos_673 :
    (∀ C : ℝ, HasDensity {n : ℕ | C < G n} 1) ∧
    ((fun X : ℕ ↦ ∑ n ∈ Finset.Icc 1 X, G n) ~[atTop] fun X : ℕ ↦ (X : ℝ) * log X) ∧
    Tendsto (fun X : ℕ ↦ (∑ n ∈ Finset.Icc 1 X, G n) / X) atTop atTop := by
  sorry

end Erdos673
