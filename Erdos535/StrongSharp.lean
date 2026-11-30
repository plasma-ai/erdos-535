module

public import Erdos535.StrongProduct
public import Erdos535.StrongWeighted

/-! # The optimal upper bound for the strong gcd variant -/

@[expose] public section

namespace Erdos535

/-- The largest size of an admissible family with a fixed number of prime factors. -/
noncomputable def strongExtremal (r k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ A : Finset ℕ, AllBigOmega k A ∧
    NoConstantPairwiseGcdCoprimeSubsets r A ∧ A.card = n}

/-- Disjoint-prime amplification removes the linear factor in the weighted bound. -/
theorem strong_card_le_optimalBase {r k : ℕ} (hr : 3 ≤ r)
    (hB : BddAbove (baseCandidates r)) (A : Finset ℕ) (hA : AllBigOmega k A)
    (hav : NoConstantPairwiseGcdCoprimeSubsets r A) :
    (A.card : ℝ) ≤ (1 + optimalBase r) ^ k := by
  have hb := two_le_optimalBase hr hB
  exact strong_bound_of_polynomial_bound hr (by linarith : 0 < 1 + optimalBase r)
    (fun _ B hBΩ hBfree => strong_weighted_bound hr hB B hBΩ hBfree) A hA hav

private theorem strong_families_bdd {r k : ℕ} (hr : 3 ≤ r)
    (hB : BddAbove (baseCandidates r)) :
    BddAbove {n : ℕ | ∃ A : Finset ℕ, AllBigOmega k A ∧
      NoConstantPairwiseGcdCoprimeSubsets r A ∧ A.card = n} := by
  refine ⟨⌈(1 + optimalBase r) ^ k⌉₊, ?_⟩
  rintro _ ⟨A, hA, hav, rfl⟩
  exact_mod_cast (strong_card_le_optimalBase hr hB A hA hav).trans (Nat.le_ceil _)

/-- Every explicit admissible family gives a lower bound for the strong extremal function. -/
theorem le_strongExtremal_of_strong_family {r k : ℕ} (hr : 3 ≤ r)
    (hB : BddAbove (baseCandidates r)) (A : Finset ℕ) (hA : AllBigOmega k A)
    (hav : NoConstantPairwiseGcdCoprimeSubsets r A) :
    A.card ≤ strongExtremal r k :=
  le_csSup (strong_families_bdd hr hB) ⟨A, hA, hav, rfl⟩

/-- The maximum is attained by a finite family. -/
theorem exists_card_strongExtremal {r k : ℕ} (hr : 3 ≤ r)
    (hB : BddAbove (baseCandidates r)) :
    ∃ A : Finset ℕ, AllBigOmega k A ∧ NoConstantPairwiseGcdCoprimeSubsets r A ∧
      A.card = strongExtremal r k := by
  apply Nat.sSup_mem ?_ (strong_families_bdd hr hB)
  refine ⟨0, ∅, by simp [AllBigOmega], ?_, by simp⟩
  intro S hS hr' _
  have h := Finset.card_le_card hS
  simp only [Finset.card_empty] at h
  omega

/-- The strong extremal function has the upper bound with optimal exponential base. -/
theorem strongExtremal_le {r k : ℕ} (hr : 3 ≤ r)
    (hB : BddAbove (baseCandidates r)) :
    (strongExtremal r k : ℝ) ≤ (1 + optimalBase r) ^ k := by
  obtain ⟨A, hA, hav, hcard⟩ := exists_card_strongExtremal (k := k) hr hB
  rw [← hcard]
  exact strong_card_le_optimalBase hr hB A hA hav

end Erdos535
