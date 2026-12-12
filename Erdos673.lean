module

public import Erdos673.Defs
public import Erdos673.Elementary
public import Erdos673.Asymptotic
public import Erdos673.Density

@[expose] public section

open Filter Asymptotics Real
open scoped Topology

namespace Erdos673

/--
Bundled complete resolution of Erdős Problem #673 (`JSP-000547`):
both Part (i) ($G(n) \to \infty$ for almost all $n$), Part (ii)
($\sum_{n \le X} G(n) \sim X \log X$), and the average divergence.
-/
theorem erdos_673 :
    (∀ C : ℝ, HasDensity {n : ℕ | C < G n} 1) ∧
    ((fun X : ℕ ↦ ∑ n ∈ Finset.Icc 1 X, G n) ~[atTop] fun X : ℕ ↦ (X : ℝ) * log X) ∧
    Tendsto (fun X : ℕ ↦ (∑ n ∈ Finset.Icc 1 X, G n) / X) atTop atTop :=
  ⟨erdos_673.parts.i, erdos_673.parts.ii, erdos_673.variants.average⟩

end Erdos673
