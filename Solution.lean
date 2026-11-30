module

public import Erdos535.FinalAssembly

/-!
# Proof of Erdős Problem 535: sets without r equal pairwise gcds

Comparator compares the five theorems in this module with the Mathlib-only
statements in `Challenge.lean`. The proof assembly supplies the sunflower bound
from OpenAI's vendored theorem.

The statements and docstrings of `erdos_535` and `erdos_535.variants.sunflower_strong`
come from `formal-conjectures` (`FormalConjectures/ErdosProblems/535.lean` at commit
`6fbb54f24ccc2e64dcfaffc28c58950e377110d2`). Copyright 2026 The Formal Conjectures
Authors, under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
This module drops the theorem category attributes and supplies term proofs from
the imported proof assembly in place of the upstream placeholders.
-/

@[expose] public section

open ArithmeticFunction
open Filter Real
open scoped Omega Topology

namespace Erdos535

/--
Let $r \geq 3$, and let $f_r(N)$ denote the size of the largest subset of $\{1,\ldots,N\}$
such that no subset of size $r$ has the same pairwise greatest common divisor between all
elements. Erdős [Er64] proved that $f_3(N) > N^{c/\log\log N}$ for some constant $c > 0$, and
conjectured this should also be an upper bound; here we state the conjectural upper bound
for all $r \geq 3$.

See also [536].
-/
theorem erdos_535 : ∀ r ≥ 3, ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ))) :=
  erdos_535_proved

/-- The normalized logarithm has leading constant `log (optimalBase r)`. -/
theorem erdos_535_sharp {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (normalizedLog r) atTop (𝓝 (Real.log (optimalBase r))) :=
  erdos_535_sharp_proved hr

/--
Erdős [Er73] records that Abbott pointed out the ordinary sunflower conjecture
does not seem to suffice here. The stronger auxiliary conjecture uses $Ω(n)=k$,
i.e. prime factors counted with multiplicity; this stronger statement would imply
the conjectured upper bound for $f_r(N)$.
-/
theorem erdos_535.variants.sunflower_strong {r : ℕ} (hr : 3 ≤ r) :
    ∃ c_r > (0 : ℝ),
      ∀ k : ℕ, ∀ A : Finset ℕ,
        AllBigOmega k A →
        NoConstantPairwiseGcdCoprimeSubsets r A →
        (A.card : ℝ) ≤ c_r ^ k :=
  sunflower_strong_proved hr

/-- The strong extremal function has exponential growth base `1 + optimalBase r`. -/
theorem erdos_535_strong_sharp {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun k : ℕ => (strongExtremal r k : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 (1 + optimalBase r)) :=
  erdos_535_strong_sharp_proved hr

/-- The strong extremal function is bounded by `(1 + optimalBase r) ^ k` at every width. -/
theorem erdos_535_strong_explicit {r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    (strongExtremal r k : ℝ) ≤ (1 + optimalBase r) ^ k :=
  erdos_535_strong_explicit_proved hr k

end Erdos535
