module

public import Erdos535.OptimalBase
public import Erdos535.Padding

/-! # The optimal sunflower base for families of bounded set size -/

@[expose] public section

open scoped Classical

namespace Erdos535

/-- Enlarge the ground type and pad the sets of a sunflower-free family to
uniform size without changing the number of sets. -/
theorem exists_uniform_extension {α : Type*} [DecidableEq α] {r m : ℕ}
    {F : Finset (Finset α)} (hF : ∀ A ∈ F, A.card ≤ m) (hfree : SunflowerFree r F) :
    ∃ P : Finset (Finset (α ⊕ (Finset α × ℕ))),
      Uniform m P ∧ SunflowerFree r P ∧ P.card = F.card := by
  obtain ⟨P, hcard, hP, hrestrict⟩ := exists_uniform_family_card_eq (r := r) F hF
  refine ⟨P, hP, ?_, hcard⟩
  intro H hH hHcard
  rintro ⟨K, hK⟩
  obtain ⟨G, hG, hGcard, hcore⟩ := hrestrict H hH hHcard ⟨K, by
    intro A hA B hB hne x
    simpa only [Finset.mem_inter] using
      Iff.of_eq (congrArg (fun S => x ∈ S) (hK A hA B hB hne))⟩
  exact hfree G hG hGcard hcore

/-- The optimal uniform sunflower base also bounds sunflower-free families whose
individual sets have cardinality at most `m`. -/
theorem card_le_optimalBase_pow_of_card_le {α : Type*} [DecidableEq α]
    {r m : ℕ} (hB : BddAbove (baseCandidates r))
    {F : Finset (Finset α)} (hF : ∀ A ∈ F, A.card ≤ m) (hfree : SunflowerFree r F) :
    (F.card : ℝ) ≤ optimalBase r ^ m := by
  obtain ⟨P, hP, hPfree, hcard⟩ := exists_uniform_extension hF hfree
  simpa only [hcard] using card_le_optimalBase_pow_of_any hB hP hPfree

end Erdos535
