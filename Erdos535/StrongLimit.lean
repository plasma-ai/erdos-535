module

public import Erdos535.StrongLowerAnalysis
public import Erdos535.StrongLowerEnvelope
public import Erdos535.StrongSharp

/-! # The sharp exponential growth rate for the strong variant -/

@[expose] public section

namespace Erdos535

open Filter
open scoped Topology

/-- The optimal exponential base of the coprime-quotient variant equals one
plus the optimal uniform sunflower base. -/
theorem tendsto_strongExtremal_root {r : ℕ} (hr : 3 ≤ r)
    (hB : BddAbove (baseCandidates r)) :
    Tendsto (fun k : ℕ => (strongExtremal r k : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 (1 + optimalBase r)) := by
  have hbase : 1 < optimalBase r := lt_of_lt_of_le (by norm_num) (two_le_optimalBase hr hB)
  refine tendsto_root_of_exp_lower_upper hbase
    (fun _ => Nat.cast_nonneg _) (fun _ => strongExtremal_le hr hB) ?_
  intro b hb hbBase
  obtain ⟨c, hc, hLower⟩ := exists_strong_family_lower_envelope hr hb hbBase
  refine ⟨c, hc, fun k hk => ?_⟩
  obtain ⟨A, hA, hAvoid, hCard⟩ := hLower k hk
  have hle : (A.card : ℝ) ≤ strongExtremal r k := by
    exact_mod_cast le_strongExtremal_of_strong_family hr hB A hA hAvoid
  exact hCard.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

end Erdos535
