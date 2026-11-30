module

public import Solution

/-!
# Statement check

Checks that the suprema in `Challenge.lean` take their intended values for every `r ≥ 3`.
The attainable bases are bounded above, so `optimalBase r` is a real supremum and not
Mathlib's value `sSup s = 0` for a set `s` that is not bounded above. It is at least `2`,
every `r`-sunflower-free family of `m`-element sets over any ground type has at most
`optimalBase r ^ m` members, and every smaller base is exceeded by some family. The
supremum defining `strongExtremal r k` is attained by an admissible set. Run it on a built
library with `lake env lean` on this file; it prints the axioms of these theorems.
-/

@[expose] public section

open Erdos535 (AllBigOmega NoConstantPairwiseGcdCoprimeSubsets SunflowerFree Uniform
  baseCandidates optimalBase strongExtremal)

namespace StatementCheck

/-- The attainable bases are bounded above, by OpenAI's uniform sunflower bound. -/
theorem baseCandidates_bddAbove {r : ℕ} (hr : 3 ≤ r) : BddAbove (baseCandidates r) := by
  obtain ⟨C, _, hSun⟩ : ∃ C : ℕ, 1 ≤ C ∧ Erdos535.UniformSunflowerBound r C :=
    OAI.Combinatorics.Sunflower.erdosRadoSunflower r hr
  exact Erdos535.bddAbove_of_uniformSunflowerBound hSun

/-- The optimal base is at least `2`. -/
theorem two_le_optimalBase {r : ℕ} (hr : 3 ≤ r) : 2 ≤ optimalBase r :=
  Erdos535.two_le_optimalBase hr (baseCandidates_bddAbove hr)

/-- Every `r`-sunflower-free family of `m`-element sets, over any ground type, has at most
`optimalBase r ^ m` members. -/
theorem card_le_optimalBase_pow {α : Type*} [DecidableEq α] {r m : ℕ} (hr : 3 ≤ r)
    {F : Finset (Finset α)} (hF : Uniform m F) (hfree : SunflowerFree r F) :
    (F.card : ℝ) ≤ optimalBase r ^ m :=
  Erdos535.card_le_optimalBase_pow_of_any (baseCandidates_bddAbove hr) hF hfree

/-- Every base below `optimalBase r` is exceeded by some `r`-sunflower-free uniform family. -/
theorem exists_family_of_lt_optimalBase {r : ℕ} (hr : 3 ≤ r) {x : ℝ}
    (hx : x < optimalBase r) :
    ∃ m : ℕ, 0 < m ∧ ∃ F : Finset (Finset ℕ),
      Uniform m F ∧ SunflowerFree r F ∧ x < (F.card : ℝ) ^ (1 / (m : ℝ)) :=
  Erdos535.exists_family_of_lt_optimalBase hr hx

/-- The supremum defining `strongExtremal r k` is attained by an admissible set. -/
theorem exists_card_strongExtremal {r k : ℕ} (hr : 3 ≤ r) :
    ∃ A : Finset ℕ, AllBigOmega k A ∧ NoConstantPairwiseGcdCoprimeSubsets r A ∧
      A.card = strongExtremal r k :=
  Erdos535.exists_card_strongExtremal hr (baseCandidates_bddAbove hr)

end StatementCheck

#print axioms StatementCheck.baseCandidates_bddAbove
#print axioms StatementCheck.two_le_optimalBase
#print axioms StatementCheck.card_le_optimalBase_pow
#print axioms StatementCheck.exists_family_of_lt_optimalBase
#print axioms StatementCheck.exists_card_strongExtremal
