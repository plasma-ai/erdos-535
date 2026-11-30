/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from google-deepmind/formal-conjectures at revision
6fbb54f24ccc2e64dcfaffc28c58950e377110d2: `Erdos535.NoConstantPairwiseGcdCoprimeSubsets`,
`Erdos535.AllBigOmega` and `Erdos535.f` from FormalConjectures/ErdosProblems/535.lean.
The umbrella import is replaced by specific Mathlib modules. The definition `Conjecture` at
the end of this file is a local addition.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statement of Erdős Problem 535

`NoConstantPairwiseGcdCoprimeSubsets`, `AllBigOmega` and `f` are the definitions of Formal
Conjectures, and `Challenge.lean` repeats them; Comparator requires them to agree exactly.
The open theorems of the Formal Conjectures entry are not included. `Conjecture`, the
statement of `erdos_535` as a proposition, is a local addition.
-/

@[expose] public section

namespace Erdos535

open ArithmeticFunction Filter Real
open scoped Omega

/-- No `r`-subset has constant pairwise GCD with coprime quotients. -/
def NoConstantPairwiseGcdCoprimeSubsets (r : ℕ) (A : Finset ℕ) : Prop :=
  ∀ S ⊆ A, S.card = r →
    ¬ (∃ d, 0 < d ∧ (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d) ∧
      ∀ a ∈ S, ∃ b, a = d * b ∧ Nat.gcd b d = 1)

/--
All elements of `A` are positive and have exactly `k` prime factors,
counted with multiplicity.

Erdős [Er73] explains that Abbott pointed out the ordinary sunflower conjecture
does not seem to suffice for Problem 535; the corrected stronger auxiliary
statement uses $Ω$, not $ω$.
-/
def AllBigOmega (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, 1 ≤ a ∧ Ω a = k

/-- `f r N` is the maximum size of a subset `A ⊆ {1,…,N}` such that no `r`-element
subset of `A` has constant pairwise GCD. -/
noncomputable def f (r N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
    (∀ S ⊆ A, S.card = r →
      ¬ (∃ d, (S : Set ℕ).Pairwise fun a b => Nat.gcd a b = d)) ∧
    A.card = k}

/-! Local additions, not part of Formal Conjectures. -/

/-- The complete upper-bound conjecture for all fixed petal counts. -/
def Conjecture : Prop :=
  ∀ r ≥ 3, ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop, (f r N : ℝ) ≤ (N : ℝ) ^ (c / log (log (N : ℝ)))

end Erdos535
