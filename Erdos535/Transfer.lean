module

public import Erdos535.Cutoff
public import Erdos535.UpperAsymptotic

/-! # From a uniform sunflower bound to the equal-gcd bound -/

@[expose] public section

namespace Erdos535

open Filter

/-- The equal-gcd upper bound follows from a uniform exponential sunflower bound
for the same number of petals. -/
theorem eventual_upper_of_sunflower_bound {r C : ℕ}
    (hC : 1 ≤ C) (hSun : UniformSunflowerBound r C) :
    ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^ (c / Real.log (Real.log (N : ℝ))) := by
  have hC' : 1 ≤ (C : ℝ) := by exact_mod_cast hC
  refine ⟨Real.log (C : ℝ) + 1, by linarith [Real.log_nonneg hC'], ?_⟩
  filter_upwards [eventually_cutoff_bound (C : ℝ) hC' 1 zero_lt_one] with N h
  obtain ⟨_, y, hy, K, m, rfl, rfl, hN⟩ := h
  refine le_trans ?_ hN
  exact_mod_cast (f_le_of_cutoff (N := N) hy hSun)

/-- The arithmetic transfer for the full quantifier structure of Problem 535. -/
theorem conjecture_of_sunflower_bound
    (hSun : ∀ r ≥ 3, ∃ C : ℕ, 1 ≤ C ∧ UniformSunflowerBound r C) :
    Conjecture := by
  intro r hr
  obtain ⟨C, hC, hSun⟩ := hSun r hr
  exact eventual_upper_of_sunflower_bound hC hSun

end Erdos535
