module

public import Erdos535.OptimalBase
public import Erdos535.Strong
public import Erdos535.StrongWeights

/-! # The strong gcd bound by weighted exponent choices -/

@[expose] public section

open ArithmeticFunction
open scoped BigOperators Classical Omega

namespace Erdos535

private theorem matching_support_inj {P A : Finset ℕ} {k : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hP : ∀ a ∈ A, a.primeFactors ⊆ P)
    (choice : P → Fin (k + 1)) :
    Set.InjOn Nat.primeFactors (↑(A.filter (MatchesExponents choice)) : Set ℕ) := by
  intro a ha b hb hab
  have ⟨haA, haV⟩ := Finset.mem_filter.mp ha
  have ⟨hbA, hbV⟩ := Finset.mem_filter.mp hb
  apply Nat.factorization_inj (hpos a haA).ne' (hpos b hbA).ne'
  ext p
  by_cases hp : p ∈ a.primeFactors
  · let q : P := ⟨p, hP a haA hp⟩
    have hpb : p ∈ b.primeFactors := hab ▸ hp
    exact (haV q hp).symm.trans (hbV q hpb)
  · have hpb : p ∉ b.primeFactors := hab ▸ hp
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp hpb
    exact hp.trans hpb.symm

private theorem matching_supports_free {P A : Finset ℕ} {r k : ℕ}
    (hr : 3 ≤ r) (hpos : ∀ a ∈ A, 0 < a) (hP : ∀ a ∈ A, a.primeFactors ⊆ P)
    (hav : NoConstantPairwiseGcdCoprimeSubsets r A)
    (choice : P → Fin (k + 1)) :
    SunflowerFree r ((A.filter (MatchesExponents choice)).image Nat.primeFactors) := by
  intro G hG hcard
  rintro ⟨K, hK⟩
  let A' := A.filter (MatchesExponents choice)
  let S := A'.filter fun a => a.primeFactors ∈ G
  have hSA' : S ⊆ A' := Finset.filter_subset _ _
  have hSA : S ⊆ A := hSA'.trans (Finset.filter_subset _ _)
  have hinj := matching_support_inj hpos hP choice
  have himg : S.image Nat.primeFactors = G := by
    ext B
    constructor
    · intro hB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp ha).2
    · intro hB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hG hB)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hB⟩, rfl⟩
  have hS : S.card = r := by
    rw [← Finset.card_image_of_injOn (hinj.mono hSA' : Set.InjOn Nat.primeFactors (S : Set ℕ)),
      himg, hcard]
  let v (p : ℕ) := if hp : p ∈ P then (choice ⟨p, hp⟩).val else 0
  apply hav S hSA hS
  apply exists_strong_tuple_of_support_sunflower hr hS (fun a ha => hpos a (hSA ha)) v
    (K := K)
  · intro a ha p hp
    have haV := (Finset.mem_filter.mp (hSA' ha)).2
    change a.factorization p = if hp' : p ∈ P then (choice ⟨p, hp'⟩).val else 0
    rw [dite_eq_left (hP a (hSA ha) hp)]
    exact (haV ⟨p, hP a (hSA ha) hp⟩ hp).symm
  · intro a ha b hb hab
    exact hK _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
      (fun e => hab (hinj (hSA' ha) (hSA' hb) e))

/-- Weighted exponent choices bound the strong variant by the sharp base times a
linear factor in the number of prime factors. -/
theorem strong_weighted_bound {r k : ℕ} (hr : 3 ≤ r)
    (hB : BddAbove (baseCandidates r)) (A : Finset ℕ) (hA : AllBigOmega k A)
    (hav : NoConstantPairwiseGcdCoprimeSubsets r A) :
    (A.card : ℝ) ≤ ((k : ℝ) + 1) * (1 + optimalBase r) ^ k := by
  let b := optimalBase r
  have hb : 0 < b := lt_of_lt_of_le (by norm_num) (two_le_optimalBase hr hB)
  let P := A.biUnion Nat.primeFactors
  let R (f : P → Fin (k + 1)) := A.filter (MatchesExponents f)
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => (hA a ha).1
  have hP : ∀ a ∈ A, a.primeFactors ⊆ P :=
    fun a ha p hp => Finset.mem_biUnion.mpr ⟨a, ha, hp⟩
  have hcount (f : P → Fin (k + 1)) (m : ℕ) :
      (((R f).filter fun a => a.primeFactors.card = m).card : ℝ) ≤ b ^ m := by
    let T := (R f).filter fun a => a.primeFactors.card = m
    have hsub : T ⊆ R f := Finset.filter_subset _ _
    have hU : Uniform m (T.image Nat.primeFactors) := by
      intro B hB'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hB'
      exact (Finset.mem_filter.mp ha).2
    have hfree : SunflowerFree r (T.image Nat.primeFactors) :=
      fun G hG hG' => matching_supports_free hr hpos hP hav f G
        (hG.trans (Finset.image_subset_image hsub)) hG'
    have hi := (matching_support_inj hpos hP f).mono hsub
    have hle := card_le_optimalBase_pow hB hU hfree
    rwa [Finset.card_image_of_injOn hi] at hle
  have hsum (f : P → Fin (k + 1)) :
      ∑ a ∈ R f, (b ^ a.primeFactors.card)⁻¹ ≤ (k : ℝ) + 1 := by
    have hmaps : ∀ a ∈ R f, a.primeFactors.card ∈ Finset.range (k + 1) := by
      intro a ha
      apply Finset.mem_range.mpr
      have hle := card_primeFactors_le_Omega a
      rw [(hA a (Finset.mem_filter.mp ha).1).2] at hle
      omega
    calc
      ∑ a ∈ R f, (b ^ a.primeFactors.card)⁻¹ =
          ∑ m ∈ Finset.range (k + 1), ∑ a ∈ (R f).filter (fun a => a.primeFactors.card = m),
            (b ^ a.primeFactors.card)⁻¹ :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ _m ∈ Finset.range (k + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        calc
          ∑ a ∈ (R f).filter (fun a => a.primeFactors.card = m), (b ^ a.primeFactors.card)⁻¹ =
              ∑ _a ∈ (R f).filter (fun a => a.primeFactors.card = m), (b ^ m)⁻¹ := by
            exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
          _ = (((R f).filter fun a => a.primeFactors.card = m).card : ℝ) * (b ^ m)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hb _), one_mul]
            exact hcount f m
      _ = (k : ℝ) + 1 := by simp
  have hexpect :
      ∑ f : P → Fin (k + 1), choiceWeight b f * ∑ a ∈ R f, (b ^ a.primeFactors.card)⁻¹ =
        (A.card : ℝ) / (1 + b) ^ k := by
    calc
      _ = ∑ f : P → Fin (k + 1), ∑ a ∈ A,
            (if MatchesExponents f a then choiceWeight b f else 0) *
              (b ^ a.primeFactors.card)⁻¹ := by
        refine Finset.sum_congr rfl fun f _ => ?_
        change choiceWeight b f * (∑ a ∈ A.filter (MatchesExponents f),
          (b ^ a.primeFactors.card)⁻¹) = _
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : MatchesExponents f a <;> simp [h]
      _ = ∑ a ∈ A, ∑ f : P → Fin (k + 1),
            (if MatchesExponents f a then choiceWeight b f else 0) * (b ^ a.primeFactors.card)⁻¹ :=
        Finset.sum_comm
      _ = ∑ _a ∈ A, ((1 + b) ^ k)⁻¹ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.sum_mul, sum_choiceWeight_matching hb (hP a ha) (hA a ha).2]
        field_simp
      _ = _ := by simp [div_eq_mul_inv]
  have hexpect_le :
      ∑ f : P → Fin (k + 1), choiceWeight b f * ∑ a ∈ R f, (b ^ a.primeFactors.card)⁻¹ ≤
        (k : ℝ) + 1 := by
    calc
      _ ≤ ∑ f : P → Fin (k + 1), choiceWeight b f * ((k : ℝ) + 1) :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hsum f) (choiceWeight_nonneg hb f)
      _ = _ := by rw [← Finset.sum_mul, sum_choiceWeight hb, one_mul]
  rw [hexpect] at hexpect_le
  exact (div_le_iff₀ (pow_pos (by positivity : 0 < 1 + b) k)).mp hexpect_le

end Erdos535
