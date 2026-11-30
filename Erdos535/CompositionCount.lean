module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic

/-! # Positive exponent assignments -/

@[expose] public section

open scoped BigOperators

namespace Erdos535

/-- Add one to each coordinate of a weak composition. -/
def shiftAssignment (α : Type*) : (α →₀ ℕ) ↪ (α → ℕ) where
  toFun g i := g i + 1
  inj' := by
    intro g h he
    ext i
    have hi := congrFun he i
    change g i + 1 = h i + 1 at hi
    omega

/-- Positive assignments on a finite type with total exponent `k`. -/
noncomputable def positiveAssignments (k : ℕ) (α : Type*) [Fintype α] :
    Finset (α → ℕ) := by
  classical
  exact if Fintype.card α ≤ k then
    ((Finset.univ : Finset α).finsuppAntidiag (k - Fintype.card α)).map
      (shiftAssignment α)
  else ∅

/-- An assignment is listed exactly when its entries are positive and sum to `k`. -/
theorem mem_positiveAssignments {k : ℕ} {α : Type*} [Fintype α] {f : α → ℕ} :
    f ∈ positiveAssignments k α ↔ (∀ i, 0 < f i) ∧ ∑ i, f i = k := by
  classical
  by_cases hk : Fintype.card α ≤ k
  · rw [positiveAssignments, ite_eq_left hk, Finset.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hsum := (Finset.mem_finsuppAntidiag.mp hg).1
      refine ⟨fun i => Nat.zero_lt_succ _, ?_⟩
      change ∑ i : α, (g i + 1) = k
      simp [Finset.sum_add_distrib, hsum, Nat.sub_add_cancel hk]
    · intro hf
      let g : α →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => f i - 1)
      have hshift (i : α) : g i + 1 = f i := by
        have hg : g i = f i - 1 := by simp [g]
        rw [hg]
        have hi := hf.1 i
        omega
      refine ⟨g, Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, funext hshift⟩
      have hs : (∑ i : α, g i) + Fintype.card α = k := calc
        (∑ i : α, g i) + Fintype.card α = ∑ i : α, (g i + 1) := by
          simp [Finset.sum_add_distrib]
        _ = ∑ i : α, f i := Finset.sum_congr rfl fun i _ => hshift i
        _ = k := hf.2
      change (∑ i : α, g i) = k - Fintype.card α
      omega
  · rw [positiveAssignments, ite_eq_right hk]
    refine ⟨fun h => (Finset.notMem_empty _ h).elim, fun hf => False.elim ?_⟩
    have hs : (∑ i : α, (1 : ℕ)) ≤ ∑ i : α, f i :=
      Finset.sum_le_sum fun i _ => hf.1 i
    apply hk
    simpa [hf.2] using hs

/-- Count positive compositions by choosing the gaps that separate their parts. -/
theorem card_positiveAssignments {k : ℕ} {α : Type*} [Fintype α]
    (hpos : 0 < Fintype.card α) (hle : Fintype.card α ≤ k) :
    (positiveAssignments k α).card = (k - 1).choose (Fintype.card α - 1) := by
  classical
  rw [positiveAssignments, ite_eq_left hle, Finset.card_map,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ]
  have hsum : Fintype.card α + (k - Fintype.card α) - 1 = k - 1 := by omega
  rw [hsum]
  exact Nat.choose_symm_of_eq_add (by omega)

/-- The largest weighted term in the composition count is at least the
mean of the terms in the binomial expansion. -/
theorem exists_large_composition_term {k : ℕ} (hk : 0 < k) (b : ℝ) :
    ∃ m : ℕ, 0 < m ∧ m ≤ k ∧
      b * (1 + b) ^ (k - 1) ≤
        (k : ℝ) * (b ^ m * ((k - 1).choose (m - 1) : ℝ)) := by
  let term (j : ℕ) := b ^ (j + 1) * ((k - 1).choose j : ℝ)
  obtain ⟨j, hj, hmax⟩ :=
    Finset.exists_max_image (Finset.range k) term ⟨0, Finset.mem_range.mpr hk⟩
  have hsum : (∑ i ∈ Finset.range k, term i) ≤ (k : ℝ) * term j := calc
    (∑ i ∈ Finset.range k, term i) ≤ ∑ _i ∈ Finset.range k, term j :=
      Finset.sum_le_sum hmax
    _ = (k : ℝ) * term j := by simp [nsmul_eq_mul]
  have heq : b * (1 + b) ^ (k - 1) = ∑ i ∈ Finset.range k, term i := by
    rw [add_comm 1 b, add_pow, Nat.sub_add_cancel hk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [term, pow_succ' b, mul_assoc]
  rw [← heq] at hsum
  exact ⟨j + 1, Nat.zero_lt_succ _, Nat.succ_le_of_lt (Finset.mem_range.mp hj), by
    simpa [term] using hsum⟩

end Erdos535
