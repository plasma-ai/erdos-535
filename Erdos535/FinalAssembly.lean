module

public import Erdos535.SharpLimit
public import Erdos535.StrongLimit
public import Erdos535.Transfer
public import OAI.Combinatorics.Sunflower.FixedBase

/-!
# Assembly of Erdős Problem 535: sets without r equal pairwise gcds

The library proves each compared theorem from a uniform exponential sunflower bound
(`UniformSunflowerBound`) or from the finiteness of the optimal sunflower base
(`BddAbove (baseCandidates r)`), which that bound implies
(`bddAbove_of_uniformSunflowerBound`). OpenAI's vendored theorem
`OAI.Combinatorics.Sunflower.erdosRadoSunflower` supplies the bound at every `r ≥ 3`.
-/

@[expose] public section

namespace Erdos535

open Filter
open scoped Topology

private theorem uniform_sunflower_bound (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ UniformSunflowerBound r C :=
  OAI.Combinatorics.Sunflower.erdosRadoSunflower r hr

private theorem optimalBase_bounded {r : ℕ} (hr : 3 ≤ r) :
    BddAbove (baseCandidates r) := by
  obtain ⟨C, _, hSun⟩ := uniform_sunflower_bound r hr
  exact bddAbove_of_uniformSunflowerBound (C := C) hSun

/-- Erdős Problem 535: for every `r ≥ 3`, `f r N ≤ N ^ (c / log (log N))` for large `N`. -/
theorem erdos_535_proved : ∀ r ≥ 3, ∃ c > (0 : ℝ),
    ∀ᶠ (N : ℕ) in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) :=
  conjecture_of_sunflower_bound uniform_sunflower_bound

/-- The normalized logarithm has leading constant `log (optimalBase r)`. -/
theorem erdos_535_sharp_proved {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (normalizedLog r) atTop (𝓝 (Real.log (optimalBase r))) :=
  tendsto_normalizedLog hr (optimalBase_bounded hr)

/-- The coprime-quotient variant: admissible sets of integers with `k` prime factors,
counted with multiplicity, have at most `c ^ k` members. -/
theorem sunflower_strong_proved {r : ℕ} (hr : 3 ≤ r) :
    ∃ c > (0 : ℝ), ∀ k : ℕ, ∀ A : Finset ℕ,
      AllBigOmega k A → NoConstantPairwiseGcdCoprimeSubsets r A →
        (A.card : ℝ) ≤ c ^ k := by
  have hbase := optimalBase_bounded hr
  refine ⟨1 + optimalBase r, by linarith [two_le_optimalBase hr hbase], ?_⟩
  intro k A hA hAvoid
  exact strong_card_le_optimalBase hr hbase A hA hAvoid

/-- The strong extremal function has exponential growth base `1 + optimalBase r`. -/
theorem erdos_535_strong_sharp_proved {r : ℕ} (hr : 3 ≤ r) :
    Tendsto (fun k : ℕ => (strongExtremal r k : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 (1 + optimalBase r)) :=
  tendsto_strongExtremal_root hr (optimalBase_bounded hr)

/-- The strong extremal function is bounded by `(1 + optimalBase r) ^ k` at every width. -/
theorem erdos_535_strong_explicit_proved {r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    (strongExtremal r k : ℝ) ≤ (1 + optimalBase r) ^ k :=
  strongExtremal_le hr (optimalBase_bounded hr)

end Erdos535
