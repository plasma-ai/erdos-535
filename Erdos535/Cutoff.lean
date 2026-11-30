module

public import Erdos535.FiniteBound
public import Mathlib.Tactic.Linarith

/-! # Logarithmic budgets for the small-prime cutoff -/

@[expose] public section

namespace Erdos535

private theorem exponent_le_log_floor {b N k : ℕ} (hb : 1 < b)
    (h : b ^ k ≤ N) :
    k ≤ ⌊Real.log (N : ℝ) / Real.log (b : ℝ)⌋₊ := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  have hp : 0 < (b : ℝ) ^ k := pow_pos (by linarith) _
  have h' : (b : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast h
  have hlog := Real.log_le_log hp h'
  rw [Real.log_pow] at hlog
  exact Nat.le_floor ((le_div_iff₀ (Real.log_pos hb')).2 hlog)

/-- Logarithmic budgets for small-prime exponents and large-prime layers. -/
theorem cutoff_bounds {N y : ℕ} (hy : 1 ≤ y) :
    (∀ a ∈ Finset.Icc 1 N, ∀ p, 0 < p → p ≤ y →
      a.factorization p ≤ ⌊Real.log (N : ℝ) / Real.log 2⌋₊) ∧
    (∀ a ∈ Finset.Icc 1 N,
      (layersAbove y a).card ≤ ⌊Real.log (N : ℝ) / Real.log ((y : ℝ) + 1)⌋₊) := by
  constructor
  · intro a ha p _ _
    obtain ⟨ha₁, haN⟩ := Finset.mem_Icc.mp ha
    exact exponent_le_log_floor (b := 2) (by decide)
      ((two_pow_factorization_le (p := p) (by omega : a ≠ 0)).trans haN)
  · intro a ha
    obtain ⟨ha₁, haN⟩ := Finset.mem_Icc.mp ha
    simpa only [Nat.cast_add, Nat.cast_one] using
      exponent_le_log_floor (b := y + 1) (by omega)
        ((pow_card_layersAbove_le (y := y) (by omega : a ≠ 0)).trans haN)

/-- The finite cutoff bound with logarithmic budgets for the exponents. -/
theorem f_le_of_cutoff {r N y C : ℕ} (hy : 1 ≤ y)
    (hSun : UniformSunflowerBound r C) :
    f r N ≤ (⌊Real.log (N : ℝ) / Real.log 2⌋₊ + 1) ^ y *
      C ^ ⌊Real.log (N : ℝ) / Real.log ((y : ℝ) + 1)⌋₊ :=
  f_le_profile_bound r N y _ _ C (cutoff_bounds hy).1 (cutoff_bounds hy).2 hSun

end Erdos535
