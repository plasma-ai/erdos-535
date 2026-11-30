module

public import Erdos535.Lower
public import Erdos535.OptimalPadding
public import Erdos535.StrongLower

/-! # Lower growth estimates for the strong variant -/

@[expose] public section

namespace Erdos535

/-- A base strictly below the optimal base yields uniform families of all ranks
with an exponential lower bound up to a fixed positive factor. -/
theorem exists_uniform_family_lower_envelope {r : ℕ} (hr : 3 ≤ r)
    {b : ℝ} (hb : 1 < b) (hbBase : b < optimalBase r) :
    ∃ c > (0 : ℝ), ∀ m : ℕ, ∃ F : Finset (Finset ℕ),
      Uniform m F ∧ SunflowerFree r F ∧ c * b ^ m ≤ F.card := by
  classical
  obtain ⟨d, hd, F, hF, hfree, hroot⟩ := exists_family_of_lt_optimalBase hr hbBase
  have hbpos : 0 < b := by linarith
  have hpow : b ^ d ≤ (F.card : ℝ) := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have h := Real.rpow_le_rpow hbpos.le hroot.le (Nat.cast_nonneg d)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hd', Real.rpow_one,
      Real.rpow_natCast] at h
    exact h
  refine ⟨(b ^ d)⁻¹, by positivity, ?_⟩
  intro m
  let t := m / d
  let B := uniformBlockProduct F t
  have hcardB : ∀ A ∈ B, A.card ≤ m := fun A hA =>
    (card_mem_uniformBlockProduct hF hA).le.trans (Nat.mul_div_le _ _)
  have hfreeB : SunflowerFree r B := by
    intro G hG hcard
    exact uniformBlockProduct_free (by omega) hF hfree G hG hcard
  obtain ⟨P, hP, hfreeP, hPcard⟩ := exists_uniform_extension hcardB hfreeB
  obtain ⟨p, hp⟩ := Countable.exists_injective_nat ((Fin t × ℕ) ⊕ (Finset (Fin t × ℕ) × ℕ))
  let e : ((Fin t × ℕ) ⊕ (Finset (Fin t × ℕ) × ℕ)) ↪ ℕ := ⟨p, hp⟩
  refine ⟨P.map (Finset.mapEmbedding e).toEmbedding, hP.map e, hfreeP.map e, ?_⟩
  rw [Finset.card_map, hPcard, card_uniformBlockProduct, Nat.cast_pow]
  have hm : m ≤ d * t + d := by
    change m ≤ d * (m / d) + d
    have hrem := Nat.mod_lt m hd
    have heq := Nat.mod_add_div m d
    omega
  calc
    (b ^ d)⁻¹ * b ^ m ≤ (b ^ d)⁻¹ * b ^ (d * t + d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hm) (by positivity)
    _ = (b ^ d) ^ t := by
      rw [pow_add, pow_mul]
      field_simp
    _ ≤ (F.card : ℝ) ^ t := pow_le_pow_left₀ (by positivity) hpow _

/-- An arbitrary base below the optimal sunflower base gives a lower estimate
for strong-variant families using the largest exponent-composition term. -/
theorem exists_strong_family_lower_envelope {r : ℕ} (hr : 3 ≤ r)
    {b : ℝ} (hb : 1 < b) (hbBase : b < optimalBase r) :
    ∃ c > (0 : ℝ), ∀ k : ℕ, 0 < k → ∃ A : Finset ℕ,
      AllBigOmega k A ∧ NoConstantPairwiseGcdCoprimeSubsets r A ∧
      c * b * (1 + b) ^ (k - 1) ≤ (k : ℝ) * A.card := by
  obtain ⟨c, hc, hEnvelope⟩ := exists_uniform_family_lower_envelope hr hb hbBase
  refine ⟨c, hc, fun k hk => ?_⟩
  obtain ⟨m, hm, hmk, hTerm⟩ := exists_large_composition_term hk b
  obtain ⟨F, hF, hfree, hBound⟩ := hEnvelope m
  obtain ⟨A, hA, hAvoid, hCard⟩ := exists_strong_family_of_uniform hm hmk hF hfree
  refine ⟨A, hA, hAvoid, ?_⟩
  rw [hCard, Nat.cast_mul]
  calc
    c * b * (1 + b) ^ (k - 1) = c * (b * (1 + b) ^ (k - 1)) := by ring
    _ ≤ c * ((k : ℝ) * (b ^ m * ((k - 1).choose (m - 1) : ℝ))) :=
      mul_le_mul_of_nonneg_left hTerm hc.le
    _ = (k : ℝ) * (c * b ^ m * ((k - 1).choose (m - 1) : ℝ)) := by ring
    _ ≤ (k : ℝ) * ((F.card : ℝ) * ((k - 1).choose (m - 1) : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hBound (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Erdos535
