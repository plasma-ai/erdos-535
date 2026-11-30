module

public import Erdos535.Layers
public import Erdos535.Padding
public import Erdos535.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.BigOperators

/-! # Counting small-prime profiles -/

@[expose] public section

open scoped BigOperators Classical

namespace Erdos535

/-- A threshold above which a family of distinct `k`-sets contains a sunflower. -/
def SunflowerThreshold (r k Q : ℕ) : Prop :=
  ∀ (α : Type) (F : Finset (Finset α)),
    (∀ U ∈ F, U.card = k) → Q < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ U ∈ G, ∀ V ∈ G, U ≠ V → U ∩ V = K

/-- A uniform sunflower theorem with exponential base `C`. -/
def UniformSunflowerBound (r C : ℕ) : Prop := ∀ k : ℕ, SunflowerThreshold r k (C ^ k)

private def profile (y K a : ℕ) : Fin y → Fin (K + 1) := fun i =>
  ⟨min (a.factorization (i.val + 1)) K, Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem factorization_eq_of_profile_eq {y K a b p : ℕ}
    (ha : ∀ q, 0 < q → q ≤ y → a.factorization q ≤ K)
    (hb : ∀ q, 0 < q → q ≤ y → b.factorization q ≤ K)
    (h : profile y K a = profile y K b) (hp : p ≤ y) :
    a.factorization p = b.factorization p := by
  by_cases hz : p = 0
  · subst p
    simp only [Nat.factorization_zero_right]
  have hp' : 0 < p := Nat.pos_of_ne_zero hz
  let i : Fin y := ⟨p - 1, by omega⟩
  have e := congrArg (fun v => (v i).val) h
  have hi : i.val + 1 = p := by
    dsimp [i]
    omega
  change min (a.factorization (i.val + 1)) K = min (b.factorization (i.val + 1)) K at e
  simpa only [hi, min_eq_left (ha p hp' hp), min_eq_left (hb p hp' hp)] using e

/-- Partition by all valuations at or below `y`. Each fibre has size at most
the sunflower threshold for the remaining prime layers. -/
theorem card_le_profile_threshold (A : Finset ℕ) (r y K m Q : ℕ)
    (hpos : ∀ a ∈ A, 0 < a)
    (hNo : ∀ T ⊆ A, T.card = r →
      ¬ ∃ d, (T : Set ℕ).Pairwise (fun a b => a.gcd b = d))
    (hK : ∀ a ∈ A, ∀ p, 0 < p → p ≤ y → a.factorization p ≤ K)
    (hm : ∀ a ∈ A, (layersAbove y a).card ≤ m)
    (hSun : SunflowerThreshold r m Q) : A.card ≤ (K + 1) ^ y * Q := by
  classical
  have hFibre (v : Fin y → Fin (K + 1)) :
      (A.filter (fun a => profile y K a = v)).card ≤ Q := by
    let B := A.filter (fun a => profile y K a = v)
    change B.card ≤ Q
    have hBA : B ⊆ A := Finset.filter_subset _ _
    have hNonzero {a : ℕ} (ha : a ∈ B) : a ≠ 0 := (hpos a (hBA ha)).ne'
    have hSmall {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B) :
        ∀ p ≤ y, a.factorization p = b.factorization p := by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact fun _ hp => factorization_eq_of_profile_eq
        (hK a (hBA ha)) (hK b (hBA hb)) (ha'.trans hb'.symm) hp
    have hInj : Set.InjOn (layersAbove y) (B : Set ℕ) := by
      intro a ha b hb he
      exact layersAbove_inj (hNonzero ha) (hNonzero hb) (hSmall ha hb) he
    by_contra hCard
    let F := B.image (layersAbove y)
    have hFCard : Q < F.card := by
      change Q < (B.image (layersAbove y)).card
      rw [Finset.card_image_of_injOn hInj]
      exact lt_of_not_ge hCard
    have hUniform : ∀ U ∈ F, U.card ≤ m := by
      intro U hU
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hU
      exact hm a (hBA ha)
    obtain ⟨G, hGF, hGCard, core, hCore⟩ :=
      exists_sunflower_of_card_le_of_threshold hSun F hUniform hFCard
    let T := B.filter (fun a => layersAbove y a ∈ G)
    have hTB : T ⊆ B := Finset.filter_subset _ _
    have hTG {a : ℕ} (ha : a ∈ T) : layersAbove y a ∈ G := (Finset.mem_filter.mp ha).2
    have hImage : T.image (layersAbove y) = G := by
      ext U
      constructor
      · intro hU
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hU
        exact hTG ha
      · intro hU
        obtain ⟨a, ha, he⟩ := Finset.mem_image.mp (hGF hU)
        apply Finset.mem_image.mpr
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, by simpa only [he] using hU⟩, he⟩
    have hTInj : Set.InjOn (layersAbove y) (T : Set ℕ) := by
      intro a ha b hb h
      exact hInj (hTB ha) (hTB hb) h
    have hTCard : T.card = r := by
      rw [← Finset.card_image_of_injOn hTInj, hImage, hGCard]
    apply hNo T (hTB.trans hBA) hTCard
    by_cases hPair : ∃ a ∈ T, ∃ b ∈ T, a ≠ b
    · obtain ⟨a, ha, b, hb, hab⟩ := hPair
      refine ⟨a.gcd b, ?_⟩
      intro c hc d hd hcd
      have hInter {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) :
          layersAbove y a ∩ layersAbove y b = core :=
        hCore _ (hTG ha) _ (hTG hb) (fun h => hne (hTInj ha hb h))
      exact gcd_eq_of_layersAbove_inter_eq
        (hNonzero (hTB hc)) (hNonzero (hTB hd)) (hNonzero (hTB ha)) (hNonzero (hTB hb))
        (hSmall (hTB hc) (hTB ha)) (hSmall (hTB hd) (hTB hb))
        ((hInter hc hd hcd).trans (hInter ha hb hab).symm)
    · exact ⟨1, fun c hc d hd hcd => (hPair ⟨c, hc, d, hd, hcd⟩).elim⟩
  calc
    A.card = ∑ v : Fin y → Fin (K + 1), (A.filter (fun a => profile y K a = v)).card :=
      Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _v : Fin y → Fin (K + 1), Q := Finset.sum_le_sum (fun v _ => hFibre v)
    _ = (K + 1) ^ y * Q := by simp

/-- The profile bound with a uniform exponential sunflower estimate. -/
theorem card_le_profile_bound (A : Finset ℕ) (r y K m C : ℕ)
    (hpos : ∀ a ∈ A, 0 < a)
    (hNo : ∀ T ⊆ A, T.card = r →
      ¬ ∃ d, (T : Set ℕ).Pairwise (fun a b => a.gcd b = d))
    (hK : ∀ a ∈ A, ∀ p, 0 < p → p ≤ y → a.factorization p ≤ K)
    (hm : ∀ a ∈ A, (layersAbove y a).card ≤ m)
    (hSun : UniformSunflowerBound r C) : A.card ≤ (K + 1) ^ y * C ^ m :=
  card_le_profile_threshold A r y K m (C ^ m) hpos hNo hK hm (hSun m)

/-- The profile bound holds for the extremal function in the conjecture. -/
theorem f_le_profile_threshold (r N y K m Q : ℕ)
    (hK : ∀ a ∈ Finset.Icc 1 N, ∀ p, 0 < p → p ≤ y → a.factorization p ≤ K)
    (hm : ∀ a ∈ Finset.Icc 1 N, (layersAbove y a).card ≤ m)
    (hSun : SunflowerThreshold r m Q) : f r N ≤ (K + 1) ^ y * Q := by
  unfold f
  apply csSup_le'
  rintro n ⟨A, hA, hNo, rfl⟩
  exact card_le_profile_threshold A r y K m Q
    (fun a ha => (Finset.mem_Icc.mp (hA ha)).1) hNo
    (fun a ha => hK a (hA ha)) (fun a ha => hm a (hA ha)) hSun

/-- The profile bound for `f` with a uniform exponential sunflower estimate. -/
theorem f_le_profile_bound (r N y K m C : ℕ)
    (hK : ∀ a ∈ Finset.Icc 1 N, ∀ p, 0 < p → p ≤ y → a.factorization p ≤ K)
    (hm : ∀ a ∈ Finset.Icc 1 N, (layersAbove y a).card ≤ m)
    (hSun : UniformSunflowerBound r C) : f r N ≤ (K + 1) ^ y * C ^ m :=
  f_le_profile_threshold r N y K m (C ^ m) hK hm (hSun m)

/-- The profile bound also applies to a real exponential base. -/
theorem f_le_profile_real_bound (r N y K m : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ a ∈ Finset.Icc 1 N, ∀ p, 0 < p → p ≤ y → a.factorization p ≤ K)
    (hm : ∀ a ∈ Finset.Icc 1 N, (layersAbove y a).card ≤ m)
    (hSun : ∀ (α : Type) (F : Finset (Finset α)),
      (∀ U ∈ F, U.card = m) → B ^ m < (F.card : ℝ) →
        ∃ G ⊆ F, G.card = r ∧ ∃ J : Finset α,
          ∀ U ∈ G, ∀ V ∈ G, U ≠ V → U ∩ V = J) :
    (f r N : ℝ) ≤ ((K : ℝ) + 1) ^ y * B ^ m := by
  have hPow : 0 ≤ B ^ m := pow_nonneg hB _
  have hThreshold : SunflowerThreshold r m (⌊B ^ m⌋₊) := by
    intro α F hUniform hCard
    exact hSun α F hUniform ((Nat.floor_lt hPow).mp hCard)
  have hNat := f_le_profile_threshold r N y K m (⌊B ^ m⌋₊) hK hm hThreshold
  calc
    (f r N : ℝ) ≤ ((K : ℝ) + 1) ^ y * (⌊B ^ m⌋₊ : ℝ) := by exact_mod_cast hNat
    _ ≤ ((K : ℝ) + 1) ^ y * B ^ m :=
      mul_le_mul_of_nonneg_left (Nat.floor_le hPow)
        (pow_nonneg (add_nonneg (Nat.cast_nonneg K) zero_le_one) _)

end Erdos535
