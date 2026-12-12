module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Instances.Real.Lemmas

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

end Erdos673
