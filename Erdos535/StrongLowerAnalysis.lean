module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Growth from the weighted composition count -/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos535

private theorem root_of_nat_pow {b : ℝ} (hb : 0 ≤ b) {k : ℕ} (hk : 0 < k) :
    (b ^ k) ^ (1 / (k : ℝ)) = b := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
  have he : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
  rw [he, Real.rpow_one]

private theorem tendsto_root_of_const_mul_pow_div_nat {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun k : ℕ => (a * b ^ k / (k : ℝ)) ^ (1 / (k : ℝ))) atTop (𝓝 b) := by
  have hconst : Tendsto (fun k : ℕ => a ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_const_rpow (b := 0) ha.ne').tendsto.comp
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hroot : Tendsto (fun k : ℕ => (k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun k : ℕ => a ^ (1 / (k : ℝ)) * b / (k : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 b) := by
    have hm : Tendsto (fun k : ℕ => a ^ (1 / (k : ℝ)) * b) atTop (𝓝 b) := by
      simpa only [one_mul] using hconst.mul (tendsto_const_nhds (x := b))
    have hd := hm.div hroot one_ne_zero
    change Tendsto (fun k : ℕ => a ^ (1 / (k : ℝ)) * b / (k : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 (b / 1)) at hd
    simpa only [div_one] using hd
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [Real.div_rpow (by positivity) hkpos.le, Real.mul_rpow ha.le (pow_nonneg hb.le _),
    root_of_nat_pow hb.le hk]

/-- A fixed linear loss has no effect on the eventual lower bound for the roots. -/
theorem eventually_lt_root_of_exponential_bound {H : ℕ → ℝ} {b c d : ℝ}
    (hb : 0 < b) (hc : 0 < c)
    (hlo : ∀ k : ℕ, 0 < k → c * b * (1 + b) ^ (k - 1) ≤ (k : ℝ) * H k)
    (hd : d < 1 + b) :
    ∀ᶠ k : ℕ in atTop, d < H k ^ (1 / (k : ℝ)) := by
  let a := c * b / (1 + b)
  have ha : 0 < a := by dsimp [a]; positivity
  have hbase : 0 < 1 + b := by positivity
  filter_upwards [(tendsto_root_of_const_mul_pow_div_nat ha hbase).eventually (lt_mem_nhds hd),
    eventually_ge_atTop (1 : ℕ)] with k hroot hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have upow : (1 + b) ^ k = (1 + b) ^ (k - 1) * (1 + b) := by
    nth_rewrite 1 [← Nat.sub_add_cancel hk]
    rw [pow_succ]
  have hexp : a * (1 + b) ^ k = c * b * (1 + b) ^ (k - 1) := calc
    a * (1 + b) ^ k = (c * b / (1 + b)) * ((1 + b) ^ (k - 1) * (1 + b)) := by
      rw [upow]
    _ = (c * b / (1 + b) * (1 + b)) * (1 + b) ^ (k - 1) := by ac_rfl
    _ = c * b * (1 + b) ^ (k - 1) := by rw [div_mul_cancel₀ _ hbase.ne']
  have hle : a * (1 + b) ^ k / (k : ℝ) ≤ H k := by
    rw [div_le_iff₀ hkpos, hexp, mul_comm (H k)]
    exact hlo k hk
  exact hroot.trans_le (Real.rpow_le_rpow (by positivity) hle (by positivity))

/-- Matching exponential envelopes determine the limit of the roots. -/
theorem tendsto_root_of_exp_lower_upper {H : ℕ → ℝ} {b : ℝ}
    (hb : 1 < b) (hH : ∀ k, 0 ≤ H k)
    (hup : ∀ k, H k ≤ (1 + b) ^ k)
    (hlo : ∀ l : ℝ, 1 < l → l < b →
      ∃ c > 0, ∀ k : ℕ, 0 < k → c * l * (1 + l) ^ (k - 1) ≤ (k : ℝ) * H k) :
    Tendsto (fun k : ℕ => H k ^ (1 / (k : ℝ))) atTop (𝓝 (1 + b)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro d hd
    have hm : max 1 (d - 1) < b := max_lt hb (by linarith)
    obtain ⟨l, hl, hlb⟩ := exists_between hm
    have h1l : 1 < l := (le_max_left 1 (d - 1)).trans_lt hl
    have hdl : d < 1 + l := by
      have hh := (le_max_right 1 (d - 1)).trans_lt hl
      linarith
    obtain ⟨c, hc, hbound⟩ := hlo l h1l hlb
    exact eventually_lt_root_of_exponential_bound (zero_lt_one.trans h1l) hc hbound hdl
  · intro d hd
    have hb0 : 0 ≤ 1 + b := by linarith
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have h : H k ^ (1 / (k : ℝ)) ≤ ((1 + b) ^ k) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (hH k) (hup k) (by positivity)
    rw [root_of_nat_pow hb0 hk] at h
    exact h.trans_lt hd

end Erdos535
