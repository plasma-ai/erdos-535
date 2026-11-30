module

public import Erdos535.Cutoff
public import Erdos535.OptimalBase
public import Erdos535.UpperAsymptotic

/-! # The upper side of the sharp normalized logarithmic limit -/

@[expose] public section

namespace Erdos535

open Filter
open scoped Classical

/-- The normalized logarithm whose limit is sought in the equal-gcd problem. -/
noncomputable def normalizedLog (r N : ℕ) : ℝ :=
  Real.log (f r N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)

/-- The optimal sunflower base gives the corresponding power upper bound
with an arbitrarily small increase in its logarithm. -/
theorem eventually_power_upper_of_optimalBase {r : ℕ} (hr : 3 ≤ r)
    (hbase : BddAbove (baseCandidates r)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (f r N : ℝ) ≤ (N : ℝ) ^
        ((Real.log (optimalBase r) + ε) / Real.log (Real.log (N : ℝ))) := by
  have hB : 1 ≤ optimalBase r := (by norm_num : (1 : ℝ) ≤ 2).trans
    (two_le_optimalBase hr hbase)
  filter_upwards [eventually_cutoff_bound (optimalBase r) hB ε hε] with N h
  obtain ⟨_, y, hy, K, m, rfl, rfl, hN⟩ := h
  refine (f_le_profile_real_bound r N y _ _ (optimalBase r)
    (zero_le_one.trans hB) (cutoff_bounds hy).1 (cutoff_bounds hy).2 ?_).trans hN
  intro α F hF hlarge
  by_contra hfree
  have hFfree : SunflowerFree r F := by
    intro G hG hcard hK
    exact hfree ⟨G, hG, hcard, hK⟩
  exact (not_lt_of_ge (card_le_optimalBase_pow_of_any hbase hF hFfree)) hlarge

/-- The upper side of the sharp normalized logarithmic limit. -/
theorem eventually_normalizedLog_le {r : ℕ} (hr : 3 ≤ r)
    (hbase : BddAbove (baseCandidates r)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, normalizedLog r N ≤ Real.log (optimalBase r) + ε := by
  have hB : 1 ≤ optimalBase r := (by norm_num : (1 : ℝ) ≤ 2).trans
    (two_le_optimalBase hr hbase)
  exact eventually_normalized_log_bound (f r) (optimalBase r) ε hB hε
    (eventually_power_upper_of_optimalBase hr hbase hε)

end Erdos535
