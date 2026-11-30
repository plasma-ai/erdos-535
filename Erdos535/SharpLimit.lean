module

public import Erdos535.Lower
public import Erdos535.SharpUpper

/-! # The sharp limit of the normalized logarithm -/

@[expose] public section

namespace Erdos535

open Filter
open scoped Topology

/-- A uniform exponential sunflower estimate implies finiteness of the
optimal sunflower base. -/
theorem bddAbove_of_uniformSunflowerBound {r C : ℕ}
    (hSun : UniformSunflowerBound r C) : BddAbove (baseCandidates r) := by
  apply baseCandidates_bddAbove (C := C)
  intro m F hF hfree
  apply le_of_not_gt
  intro h
  obtain ⟨G, hG, hcard, K, hK⟩ := hSun m ℕ F hF h
  refine hfree G hG hcard ⟨K, ?_⟩
  intro A hA B hB hAB
  ext x
  have hx := congrArg (fun U : Finset ℕ => x ∈ U) (hK A hA B hB hAB)
  simpa only [Finset.mem_inter] using Iff.of_eq hx

/-- The sharp leading growth rate of the equal-gcd extremal function. -/
theorem tendsto_normalizedLog {r : ℕ} (hr : 3 ≤ r)
    (hbase : BddAbove (baseCandidates r)) :
    Tendsto (normalizedLog r) atTop (𝓝 (Real.log (optimalBase r))) := by
  apply tendsto_order.mpr
  constructor
  · intro q hq
    exact eventually_normalizedLog_gt hr hbase hq
  · intro q hq
    have hε : 0 < (q - Real.log (optimalBase r)) / 2 := by linarith
    filter_upwards [eventually_normalizedLog_le hr hbase hε] with N hN
    linarith

end Erdos535
