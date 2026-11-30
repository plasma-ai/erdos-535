module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Asymptotics of the small-prime cutoff -/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos535

/-- The cutoff `⌊log N / (log (log N))^3⌋₊` makes the contribution from
small-prime profiles negligible at the scale `log N / log (log N)`. -/
theorem eventually_cutoff_bound (B : ℝ) (hB : 1 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      1 < N ∧ ∃ y ≥ (1 : ℕ), ∃ K m : ℕ,
        K = ⌊Real.log (N : ℝ) / Real.log 2⌋₊ ∧
        m = ⌊Real.log (N : ℝ) / Real.log ((y : ℝ) + 1)⌋₊ ∧
        ((K : ℝ) + 1) ^ y * B ^ m ≤
          (N : ℝ) ^ ((Real.log B + ε) / Real.log (Real.log (N : ℝ))) := by
  let c := Real.log B
  let e := ε / 2
  have hc : 0 ≤ c := Real.log_nonneg hB
  have he : 0 < e := half_pos hε
  have hce : 0 < c + e := add_pos_of_nonneg_of_pos hc he
  have hη : 0 < e / (3 * (c + e)) := by positivity
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hCube := hL.eventually ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound zero_lt_one)
  have hLog := hLL.eventually (Real.isLittleO_log_id_atTop.bound hη)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hL.eventually_ge_atTop (1 / Real.log 2 + 1), hLL.eventually_ge_atTop 1,
    hLL.eventually_ge_atTop (2 / e), hCube, hLog]
    with N hN hxLarge hlLarge hlSmall hCubeAt hLogAt
  let x := Real.log (N : ℝ)
  let l := Real.log x
  have hN' : 1 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN'
  change 1 / Real.log 2 + 1 ≤ x at hxLarge
  change 1 ≤ l at hlLarge
  change 2 / e ≤ l at hlSmall
  have hxOne : 1 ≤ x :=
    le_trans (by linarith [div_pos (by norm_num : (0 : ℝ) < 1) hlogTwo]) hxLarge
  have hx : 0 < x := zero_lt_one.trans_le hxOne
  have hl : 0 < l := zero_lt_one.trans_le hlLarge
  change ‖l ^ 3‖ ≤ 1 * ‖x‖ at hCubeAt
  change ‖Real.log l‖ ≤ (e / (3 * (c + e))) * ‖l‖ at hLogAt
  have hCubeLe : l ^ 3 ≤ x := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hl.le,
      abs_of_nonneg hx.le] using hCubeAt
  have hLogLe : Real.log l ≤ (e / (3 * (c + e))) * l := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hlLarge),
      abs_of_nonneg hl.le] using hLogAt
  let q := x / l ^ 3
  have hq : 1 ≤ q := (le_div_iff₀ (pow_pos hl 3)).mpr (by simpa using hCubeLe)
  let y := ⌊q⌋₊
  have hy : 1 ≤ y := Nat.le_floor (by simpa using hq)
  have hyLe : (y : ℝ) ≤ q := Nat.floor_le (zero_le_one.trans hq)
  have hqLt : q < (y : ℝ) + 1 := Nat.lt_floor_add_one q
  have hyPos : 0 < Real.log ((y : ℝ) + 1) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ y := by exact_mod_cast hy
    linarith
  let K := ⌊x / Real.log 2⌋₊
  let m := ⌊x / Real.log ((y : ℝ) + 1)⌋₊
  refine ⟨hN', y, hy, K, m, rfl, rfl, ?_⟩
  have hK : (K : ℝ) ≤ x / Real.log 2 := Nat.floor_le (by positivity)
  have hKOne : (1 : ℝ) ≤ (K : ℝ) + 1 := by
    have hKNonneg : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
    linarith
  have hm : (m : ℝ) ≤ x / Real.log ((y : ℝ) + 1) := Nat.floor_le (by positivity)
  have hKLog : Real.log ((K : ℝ) + 1) ≤ 2 * l := by
    have hquad : x / Real.log 2 + 1 ≤ x ^ 2 := calc
      x / Real.log 2 + 1 ≤ x * (1 / Real.log 2 + 1) := by
        rw [div_eq_mul_inv, one_div]
        nlinarith only [hxOne]
      _ ≤ x * x := mul_le_mul_of_nonneg_left hxLarge hx.le
      _ = x ^ 2 := (pow_two x).symm
    calc
      Real.log ((K : ℝ) + 1) ≤ Real.log (x ^ 2) :=
        Real.log_le_log (by positivity) (le_trans (add_le_add_left hK 1) hquad)
      _ = 2 * l := by simp [Real.log_pow, l]
  have hProfile : (y : ℝ) * Real.log ((K : ℝ) + 1) ≤ e / l * x := calc
    (y : ℝ) * Real.log ((K : ℝ) + 1) ≤ q * (2 * l) :=
      mul_le_mul hyLe hKLog (Real.log_nonneg hKOne) (zero_le_one.trans hq)
    _ = (2 / l) * (x / l) := by
      dsimp [q]
      field_simp
    _ ≤ e * (x / l) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (div_le_iff₀ hl).mpr (by simpa [mul_comm] using (div_le_iff₀ he).mp hlSmall)
    _ = e / l * x := by ring
  have hyLog : l - 3 * Real.log l ≤ Real.log ((y : ℝ) + 1) := by
    have h := Real.log_le_log (zero_lt_one.trans_le hq) hqLt.le
    change Real.log (x / l ^ 3) ≤ _ at h
    rw [Real.log_div hx.ne' (pow_pos hl 3).ne', Real.log_pow] at h
    simpa [l] using h
  have hBalance : 3 * Real.log l * (c + e) ≤ e * l := calc
    3 * Real.log l * (c + e) ≤ 3 * (e / (3 * (c + e)) * l) * (c + e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogLe (by norm_num)) hce.le
    _ = e * l := by field_simp [hce.ne']
  have hyCost : c * l ≤ Real.log ((y : ℝ) + 1) * (c + e) := calc
    c * l ≤ (l - 3 * Real.log l) * (c + e) := by nlinarith only [hBalance]
    _ ≤ Real.log ((y : ℝ) + 1) * (c + e) :=
      mul_le_mul_of_nonneg_right hyLog hce.le
  have hLarge : (m : ℝ) * c ≤ (c + e) / l * x := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hl).mpr
    calc
      (m : ℝ) * c * l = (m : ℝ) * (c * l) := mul_assoc ..
      _ ≤ (m : ℝ) * (Real.log ((y : ℝ) + 1) * (c + e)) :=
        mul_le_mul_of_nonneg_left hyCost (Nat.cast_nonneg _)
      _ = ((m : ℝ) * Real.log ((y : ℝ) + 1)) * (c + e) := (mul_assoc ..).symm
      _ ≤ x * (c + e) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hyPos).mp hm) hce.le
      _ = (c + e) * x := mul_comm ..
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hProduct : 0 < ((K : ℝ) + 1) ^ y * B ^ m := by positivity
  have hTotal : Real.log (((K : ℝ) + 1) ^ y * B ^ m) ≤ (c + ε) / l * x := calc
    Real.log (((K : ℝ) + 1) ^ y * B ^ m) =
        (y : ℝ) * Real.log ((K : ℝ) + 1) + (m : ℝ) * c := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ e / l * x + (c + e) / l * x := add_le_add hProfile hLarge
    _ = (c + ε) / l * x := by dsimp [e]; ring
  calc
    ((K : ℝ) + 1) ^ y * B ^ m = Real.exp (Real.log (((K : ℝ) + 1) ^ y * B ^ m)) :=
      (Real.exp_log hProduct).symm
    _ ≤ Real.exp ((c + ε) / l * x) := Real.exp_le_exp.mpr hTotal
    _ = (N : ℝ) ^ ((Real.log B + ε) / Real.log (Real.log (N : ℝ))) := by
      rw [Real.rpow_def_of_pos hNpos]
      congr 1
      exact mul_comm ..

/-- A power bound gives an upper bound on the normalized logarithm. -/
theorem eventually_normalized_log_bound (a : ℕ → ℕ) (B ε : ℝ) (hB : 1 ≤ B)
    (hε : 0 < ε)
    (h : ∀ᶠ N : ℕ in atTop, (a N : ℝ) ≤
      (N : ℝ) ^ ((Real.log B + ε) / Real.log (Real.log (N : ℝ)))) :
    ∀ᶠ N : ℕ in atTop,
      Real.log (a N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
        Real.log B + ε := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  filter_upwards [eventually_ge_atTop (2 : ℕ), hLL.eventually_gt_atTop 0, h] with
    N hN hl hNBound
  have hNOne : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hx := Real.log_pos hNOne
  change 0 < Real.log (Real.log (N : ℝ)) at hl
  by_cases ha : a N = 0
  · simpa [ha] using add_nonneg (Real.log_nonneg hB) hε.le
  have ha' : (0 : ℝ) < a N := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hLog := Real.log_le_log ha' hNBound
  rw [Real.log_rpow (zero_lt_one.trans hNOne)] at hLog
  apply (div_le_iff₀ hx).mpr
  calc
    _ ≤ (Real.log B + ε) / Real.log (Real.log (N : ℝ)) * Real.log (N : ℝ) *
        Real.log (Real.log (N : ℝ)) := mul_le_mul_of_nonneg_right hLog hl.le
    _ = (Real.log B + ε) * Real.log (N : ℝ) := by field_simp

end Erdos535
