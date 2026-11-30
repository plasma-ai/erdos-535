module

public import Mathlib.NumberTheory.Chebyshev

/-! # Prime cutoffs for the lower construction -/

@[expose] public section

open Filter Real
open scoped Topology

namespace Erdos535

/-- The number of blocks available for an embedding of width `m`. -/
noncomputable def lowerBlockCount (m : ℕ) (δ : ℝ) (N : ℕ) : ℕ :=
  ⌊(1 - δ) * log (N : ℝ) / ((m : ℝ) * log (log (N : ℝ)))⌋₊

/-- A prime cutoff large enough for a ground set of size `D` in each block. -/
noncomputable def lowerPrimeCutoff (D N : ℕ) : ℕ :=
  ⌊4 * ((D : ℝ) + 1) * log (N : ℝ)⌋₊

private theorem log_le_half {x : ℝ} (hx : 0 < x) : log x ≤ x / 2 := by
  have h₂ := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hx₂ := log_le_sub_one_of_pos (half_pos hx)
  calc
    log x = log (x / 2) + log 2 := by
      rw [← log_mul (ne_of_gt (half_pos hx)) (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      ring
    _ ≤ x / 2 := by linarith

/-- Eventually the cutoff has enough primes for all blocks and every product of the
required number of primes in that range is at most `N`. -/
theorem eventually_lowerPrimeCutoff (D m : ℕ) (hm : 0 < m) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∀ᶠ N : ℕ in atTop,
      D * lowerBlockCount m δ N ≤ (lowerPrimeCutoff D N).primesLE.card ∧
      lowerPrimeCutoff D N ^ (m * lowerBlockCount m δ N) ≤ N := by
  let B : ℝ := 4 * ((D : ℝ) + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hδ₂ : 0 < δ / 2 := half_pos hδ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hlogs : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglogs : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp hlogs
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hlogs.eventually (eventually_ge_atTop (2 : ℝ)),
    hloglogs.eventually (eventually_ge_atTop (log (B + 1) / (δ / 2)))] with
    N hN hx hlarge
  let x : ℝ := log (N : ℝ)
  let X := lowerPrimeCutoff D N
  let t := lowerBlockCount m δ N
  change 2 ≤ x at hx
  change log (B + 1) / (δ / 2) ≤ log x at hlarge
  change D * t ≤ X.primesLE.card ∧ X ^ (m * t) ≤ N
  have hx₀ : 0 < x := by linarith
  have hℓ : 0 < log x := log_pos (by linarith)
  have hXdef : X = ⌊B * x⌋₊ := rfl
  have hXle : (X : ℝ) ≤ B * x := by
    rw [hXdef]
    exact Nat.floor_le (mul_nonneg hB.le hx₀.le)
  have hXge : 3 * ((D : ℝ) + 1) * x ≤ X := by
    have hfloor := Nat.lt_floor_add_one (B * x)
    rw [← hXdef] at hfloor
    have hDx : 0 ≤ (D : ℝ) * x := by positivity
    dsimp only [B] at hfloor
    linarith
  have hX₁ : (1 : ℝ) < X := by
    have hDx : 0 ≤ (D : ℝ) * x := by positivity
    linarith
  have hX₀ : (0 : ℝ) < X := by linarith
  have hℓX := log_pos hX₁
  have hlog_upper : log ((X : ℝ) + 1) ≤ (1 + δ / 2) * log x := by
    calc
      log ((X : ℝ) + 1) ≤ log ((B + 1) * x) :=
        log_le_log (by positivity) (by nlinarith)
      _ = log (B + 1) + log x := log_mul (by positivity) hx₀.ne'
      _ ≤ (1 + δ / 2) * log x := by
        have h := (div_le_iff₀ hδ₂).mp hlarge
        linarith
  have hlog_X_upper : log (X : ℝ) ≤ (1 + δ / 2) * log x :=
    (log_le_log hX₀ (by linarith)).trans hlog_upper
  have hsmall : log ((X : ℝ) + 1) ≤ x := by
    have hδlog := mul_le_mul_of_nonneg_right (show 1 + δ / 2 ≤ (3 : ℝ) / 2 by linarith) hℓ.le
    linarith [log_le_half hx₀]
  have ht_le : (t : ℝ) ≤ (1 - δ) * x / ((m : ℝ) * log x) := by
    change (⌊(1 - δ) * x / ((m : ℝ) * log x)⌋₊ : ℝ) ≤ _
    exact Nat.floor_le (div_nonneg (mul_nonneg (sub_nonneg.mpr hδ₁.le) hx₀.le)
      (mul_nonneg (Nat.cast_nonneg m) hℓ.le))
  have hm₀ : (0 : ℝ) < m := by linarith
  have hmtlog : (m : ℝ) * (t : ℝ) * log x ≤ (1 - δ) * x := by
    calc
      (m : ℝ) * (t : ℝ) * log x = (t : ℝ) * ((m : ℝ) * log x) := by ring
      _ ≤ _ := (le_div_iff₀ (mul_pos hm₀ hℓ)).mp ht_le
  have htlog : (t : ℝ) * log x ≤ x := by
    have htm := mul_le_mul_of_nonneg_right hm' (show (0 : ℝ) ≤ t by positivity)
    rw [one_mul] at htm
    have h := (mul_le_mul_of_nonneg_right htm hℓ.le).trans hmtlog
    exact h.trans (by nlinarith)
  have hlog₂ : (1 : ℝ) / 2 ≤ log 2 := by
    have h : (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [← h]
    exact one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  constructor
  · rw [Nat.primesLE_card_eq_primeCounting]
    have hnum : (3 : ℝ) / 2 * (D : ℝ) * x ≤ (X : ℝ) * log 2 - log ((X : ℝ) + 1) := by
      have h₂ := mul_le_mul_of_nonneg_left hlog₂ hX₀.le
      linarith
    have hlog_X_coarse : log (X : ℝ) ≤ (3 : ℝ) / 2 * log x :=
      hlog_X_upper.trans (mul_le_mul_of_nonneg_right (by linarith) hℓ.le)
    have hcount : (D : ℝ) * (t : ℝ) ≤
        ((X : ℝ) * log 2 - log ((X : ℝ) + 1)) / log (X : ℝ) := by
      apply (le_div_iff₀ hℓX).2
      calc
        (D : ℝ) * (t : ℝ) * log (X : ℝ) ≤ (3 : ℝ) / 2 * (D : ℝ) * ((t : ℝ) * log x) := by
          calc
            _ ≤ (D : ℝ) * (t : ℝ) * ((3 : ℝ) / 2 * log x) :=
              mul_le_mul_of_nonneg_left hlog_X_coarse (by positivity)
            _ = _ := by ring
        _ ≤ (3 : ℝ) / 2 * (D : ℝ) * x :=
          mul_le_mul_of_nonneg_left htlog (by positivity)
        _ ≤ _ := hnum
    exact_mod_cast hcount.trans (Chebyshev.pi_ge X)
  · have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hpower : log ((X : ℝ) ^ (m * t)) ≤ log (N : ℝ) := by
      rw [log_pow, Nat.cast_mul]
      change (m : ℝ) * (t : ℝ) * log (X : ℝ) ≤ x
      calc
        _ ≤ (m : ℝ) * (t : ℝ) * ((1 + δ / 2) * log x) :=
          mul_le_mul_of_nonneg_left hlog_X_upper (by positivity)
        _ = (1 + δ / 2) * ((m : ℝ) * (t : ℝ) * log x) := by ring
        _ ≤ (1 + δ / 2) * ((1 - δ) * x) := mul_le_mul_of_nonneg_left hmtlog (by positivity)
        _ ≤ x := by
          have h : (1 + δ / 2) * (1 - δ) ≤ 1 := by nlinarith [sq_nonneg δ]
          calc
            _ = ((1 + δ / 2) * (1 - δ)) * x := by ring
            _ ≤ 1 * x := mul_le_mul_of_nonneg_right h hx₀.le
            _ = x := one_mul x
    exact_mod_cast (log_le_log_iff (pow_pos hX₀ _) hN₀).mp hpower

end Erdos535
