# JSP-000547 / Erdős Problem #673 — Complete Lean 4 Formalization

A complete, zero-`sorry`, zero-warning Lean 4 (`v4.35.0-rc2` + Mathlib `v4.35.0-rc2`) formalization of **Erdős Problem #673 (`JSP-000547`)**, covering **all parts** of the problem statement:

1. **Part (i) (`Erdos673.erdos_673.parts.i`):** For every $C \in \mathbb{R}$, the set $\{n \in \mathbb{N} \mid C < G(n)\}$ has natural density $1$ (i.e., $G(n) \to \infty$ for almost all $n$).
2. **Part (ii) (`Erdos673.erdos_673.parts.ii`):** $\sum_{n=1}^X G(n) \sim X \log X$ as $X \to \infty$.
3. **Average variant (`Erdos673.erdos_673.variants.average`):** $\frac{1}{X} \sum_{n=1}^X G(n) \to \infty$ as $X \to \infty$.
4. **Tao's inequality (`Erdos673.erdos_673.variants.tao`):** $\frac{\tau(n/m)}{m} \le G(n) \le \tau(n)$ for every divisor $m \mid n$ with $m > 1$.
5. **Bundled main theorem (`Erdos673.erdos_673`):** Conjunction of Parts (i), (ii), and the average divergence.

- **Lean formalization author:** Ryan Bethencourt (`@rbethencourt`), developed with **Open Recursion Lean (Gen 11)** AI assistance under human direction and multi-kernel verification.
- **Mathematical solvers:** Paul Erdős (1982) and Erdős–Tenenbaum (1983) *(no mathematical solver claim is made by the formalization author)*.

## Target Statements (`Challenge.lean`)

Matching `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/673.lean` and `FormalConjecturesForMathlib/Data/Set/Density.lean`:

```lean
noncomputable def G (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)

theorem erdos_673.parts.i : ∀ C : ℝ, HasDensity {n : ℕ | C < G n} 1

theorem erdos_673.parts.ii :
    (fun X : ℕ ↦ ∑ n ∈ Finset.Icc 1 X, G n) ~[atTop] fun X : ℕ ↦ (X : ℝ) * log X

theorem erdos_673.variants.average :
    Tendsto (fun X : ℕ ↦ (∑ n ∈ Finset.Icc 1 X, G n) / X) atTop atTop
```

## Proof Architecture (100% Elementary, Self-Contained)

1. **`Erdos673/Elementary.lean`**:
   - Proves Tao's inequality (`erdos_673.variants.tao`), $0 \le G(n) \le \tau(n)$, and $\tau(n) \le 2\,\tau(n/p)$ for primes $p \mid n$.
   - Proves the telescoping log lower bound $\tau(n) - 1 - \log n \le G(n)$ by applying $1 + \log x \le x$ to each term $x = d_i / d_{i+1}$.
2. **`Erdos673/Primes.lean`**:
   - Self-contained Chebyshev upper bound $\theta(N) \le (4\log 2) N$ via $\prod_{p \in (m, 2m]} p \mid \binom{2m}{m} \le 4^m$ and $\prod_{p \in (m+1, 2m+1]} p \mid \binom{2m+1}{m} \le 4^m$.
   - Self-contained Mertens' first theorem upper bound $\sum_{p \le N} \frac{\log p}{p} \le \log N + 4\log 2$ by double counting $\sum_{m \le N} \sum_{p \mid m} \log p$.
   - Self-contained Mertens' second theorem upper bound $\sum_{p \le N} \frac{1}{p} \le \log(\log N) + 8$ via discrete Abel summation and telescoping $1 - \frac{\log k}{\log(k+1)} \le \log(\log(k+1)) - \log(\log k)$.
3. **`Erdos673/DivisorHalfMoment.lean`**:
   - Finite Euler-product bound for submultiplicative functions (`euler_product_le`), yielding both divergence of $\sum_p \frac{1}{p}$ and $\sum_{n=1}^X \frac{\sqrt{\tau(n)}}{n} \le e^{8\sqrt{2}+6}(\log X)^{\sqrt{2}}$.
   - Prime-power decomposition $\log n = \sum_{p^a \mid n} \log p$ and double counting to establish the divisor half-moment bound $\sum_{n=1}^X \sqrt{\tau(n)} \le C_0 X (\log X)^{\sqrt{2}-1}$.
4. **`Erdos673/Asymptotic.lean`**:
   - Combines the pointwise cutoff $(1 - 1/K)\tau(n) - 1 - \sqrt{K \log X}\sqrt{\tau(n)} \le G(n)$ with $\sum_{n=1}^X \tau(n) = X \log X + O(X)$ and the half-moment bound ($\sqrt{2} - 3/2 < 0$) to prove `erdos_673.parts.ii` and `erdos_673.variants.average`.
5. **`Erdos673/Density.lean`**:
   - Combines $\varphi(Q_1)/Q_1 \le \exp(-\sum_{p \in P_1} 1/p)$ with a finite-CRT Chebyshev variance bound on $\{r < Q_2 : \omega_{P_2}(r) \le k\}$, Tao's inequality, and $\tau(n) \ge 2^{\omega_{P_2}(n)}$ to prove `erdos_673.parts.i`.

## Reproduction & Verification

```bash
lake build
lake env lean --stdin <<'EOF'
import Erdos673
#print axioms Erdos673.erdos_673
#print axioms Erdos673.erdos_673.parts.i
#print axioms Erdos673.erdos_673.parts.ii
#print axioms Erdos673.erdos_673.variants.average
#print axioms Erdos673.erdos_673.variants.tao
EOF
# Expected for all 5 theorems: [propext, Classical.choice, Quot.sound]

python3 scripts/check-lean-sources.py
lake comparator --inadvisably-no-sandbox --paranoid
```
