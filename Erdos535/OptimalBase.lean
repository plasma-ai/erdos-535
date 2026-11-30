module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Tactic.Positivity

/-! # The optimal exponential base for uniform sunflower-free families -/

@[expose] public section

namespace Erdos535

/-- Every set in the family has the same cardinality. -/
def Uniform {α : Type*} (m : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, A.card = m

/-- There is no subfamily of size `r` whose pairwise intersections are all equal. -/
def SunflowerFree (r : ℕ) {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ G ⊆ F, G.card = r → ¬ ∃ K : Finset α,
    ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

/-- The base attained by a family is the root of its size of degree its uniformity. -/
def baseCandidates (r : ℕ) : Set ℝ :=
  {x | ∃ m : ℕ, 0 < m ∧ ∃ F : Finset (Finset ℕ),
    Uniform m F ∧ SunflowerFree r F ∧ x = (F.card : ℝ) ^ (1 / (m : ℝ))}

/-- The least exponential base valid in every positive uniformity. -/
noncomputable def optimalBase (r : ℕ) : ℝ := sSup (baseCandidates r)

/-- A family of two singletons attains base two whenever `r ≥ 3`. -/
theorem two_mem_baseCandidates {r : ℕ} (hr : 3 ≤ r) : 2 ∈ baseCandidates r := by
  let F : Finset (Finset ℕ) := {{0}, {1}}
  have hF : F.card = 2 := by decide
  refine ⟨1, Nat.one_pos, F, ?_, ?_, by simp [hF]⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · simp
    · rw [Finset.mem_singleton] at hA
      simp [hA]
  · intro G hG hcard _
    have hle := Finset.card_le_card hG
    omega

/-- A uniform exponential bound bounds all attainable bases. -/
theorem baseCandidates_bddAbove {r C : ℕ}
    (hC : ∀ (m : ℕ) (F : Finset (Finset ℕ)),
      Uniform m F → SunflowerFree r F → F.card ≤ C ^ m) :
    BddAbove (baseCandidates r) := by
  refine ⟨(C : ℝ), ?_⟩
  rintro x ⟨m, hm, F, hF, hfree, rfl⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hcard : (F.card : ℝ) ≤ (C : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hC m F hF hfree
  calc
    (F.card : ℝ) ^ (1 / (m : ℝ)) ≤ ((C : ℝ) ^ (m : ℝ)) ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by positivity)
    _ = (C : ℝ) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hm', Real.rpow_one]

/-- The optimal base is at least the base attained by two singletons. -/
theorem two_le_optimalBase {r : ℕ} (hr : 3 ≤ r) (hB : BddAbove (baseCandidates r)) :
    2 ≤ optimalBase r :=
  le_csSup hB (two_mem_baseCandidates hr)

/-- The supremum of attainable bases gives an exponential bound in every uniformity. -/
theorem card_le_optimalBase_pow {r m : ℕ} (hB : BddAbove (baseCandidates r))
    {F : Finset (Finset ℕ)} (hF : Uniform m F) (hfree : SunflowerFree r F) :
    (F.card : ℝ) ≤ optimalBase r ^ m := by
  by_cases hm : m = 0
  · subst m
    have hsub : F ⊆ {∅} := fun A hA => by
      simpa using hF A hA
    have hcard : F.card ≤ 1 := by simpa using Finset.card_le_card hsub
    simpa using (show (F.card : ℝ) ≤ 1 by exact_mod_cast hcard)
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hmem : (F.card : ℝ) ^ (1 / (m : ℝ)) ∈ baseCandidates r :=
      ⟨m, Nat.pos_of_ne_zero hm, F, hF, hfree, rfl⟩
    have hroot : (F.card : ℝ) ^ (1 / (m : ℝ)) ≤ optimalBase r := le_csSup hB hmem
    calc
      (F.card : ℝ) = ((F.card : ℝ) ^ (1 / (m : ℝ))) ^ (m : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hm', Real.rpow_one]
      _ ≤ optimalBase r ^ (m : ℝ) :=
        Real.rpow_le_rpow (by positivity) hroot (Nat.cast_nonneg _)
      _ = optimalBase r ^ m := Real.rpow_natCast _ _

/-- A base below the supremum is exceeded by some finite sunflower-free family. -/
theorem exists_family_of_lt_optimalBase {r : ℕ} (hr : 3 ≤ r) {x : ℝ}
    (hx : x < optimalBase r) :
    ∃ m : ℕ, 0 < m ∧ ∃ F : Finset (Finset ℕ),
      Uniform m F ∧ SunflowerFree r F ∧ x < (F.card : ℝ) ^ (1 / (m : ℝ)) := by
  obtain ⟨_, ⟨m, hm, F, hF, hfree, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup ⟨2, two_mem_baseCandidates hr⟩ hx
  exact ⟨m, hm, F, hF, hfree, hlt⟩

/-- Injective relabeling preserves uniformity. -/
theorem Uniform.map {α β : Type*} {m : ℕ} {F : Finset (Finset α)}
    (hF : Uniform m F) (e : α ↪ β) :
    Uniform m (F.map (Finset.mapEmbedding e).toEmbedding) := by
  intro B hB
  obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
  simpa using hF A hA

/-- Injective relabeling preserves the absence of sunflowers. -/
theorem SunflowerFree.map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} {F : Finset (Finset α)} (hfree : SunflowerFree r F) (e : α ↪ β) :
    SunflowerFree r (F.map (Finset.mapEmbedding e).toEmbedding) := by
  classical
  intro G hG hcard
  rintro ⟨K, hK⟩
  let H := F.filter fun A => A.map e ∈ G
  have himage : H.map (Finset.mapEmbedding e).toEmbedding = G := by
    ext B
    constructor
    · intro hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      exact (Finset.mem_filter.mp hA).2
    · intro hB
      obtain ⟨A, hA, hAB⟩ := Finset.mem_map.mp (hG hB)
      have hAB' : A.map e = B := hAB
      have hAG : A.map e ∈ G := by
        rw [hAB']
        exact hB
      exact Finset.mem_map.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hAG⟩, hAB⟩
  have hHcard : H.card = r := by rw [← hcard, ← himage, Finset.card_map]
  have hHG {A : Finset α} (hA : A ∈ H) : A.map e ∈ G := (Finset.mem_filter.mp hA).2
  apply hfree H (Finset.filter_subset _ _) hHcard
  by_cases hp : ∃ A ∈ H, ∃ B ∈ H, A ≠ B
  · obtain ⟨A, hA, B, hB, hAB⟩ := hp
    refine ⟨A ∩ B, fun X hX Y hY hXY => Finset.map_injective e ?_⟩
    rw [Finset.map_inter, Finset.map_inter,
      hK _ (hHG hX) _ (hHG hY) ((Finset.map_injective e).ne hXY),
      hK _ (hHG hA) _ (hHG hB) ((Finset.map_injective e).ne hAB)]
  · exact ⟨∅, fun A hA B hB hAB => (hp ⟨A, hA, B, hB, hAB⟩).elim⟩

/-- A sunflower-free image under an embedding implies the original family is sunflower-free. -/
theorem SunflowerFree.of_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} {F : Finset (Finset α)} (e : α ↪ β)
    (hfree : SunflowerFree r (F.map (Finset.mapEmbedding e).toEmbedding)) :
    SunflowerFree r F := by
  intro G hG hcard
  rintro ⟨K, hK⟩
  let e' := (Finset.mapEmbedding e).toEmbedding
  apply hfree (G.map e') (Finset.map_subset_map.mpr hG) (by simpa using hcard)
  refine ⟨K.map e, ?_⟩
  intro X hX Y hY hXY
  obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hX
  obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hY
  have hAB : A ≠ B := fun h => hXY (congrArg e' h)
  change A.map e ∩ B.map e = K.map e
  rw [← Finset.map_inter, hK A hA B hB hAB]

/-- Replacing the ground type by the finite set of used points preserves the family. -/
theorem exists_family_on_used_points {α : Type*} [DecidableEq α]
    {r m : ℕ} {F : Finset (Finset α)} (hF : Uniform m F) (hfree : SunflowerFree r F) :
    ∃ G : Finset (Finset ↥(F.biUnion id)),
      Uniform m G ∧ SunflowerFree r G ∧ G.card = F.card := by
  classical
  let S := F.biUnion id
  let e : ↥S ↪ α := Function.Embedding.subtype _
  let G := F.image (Finset.subtype (· ∈ S))
  have hEq (A : Finset α) (hA : A ∈ F) : (A.subtype (· ∈ S)).map e = A :=
    Finset.subtype_map_of_mem fun _ ha => Finset.mem_biUnion.mpr ⟨A, hA, ha⟩
  have hG : G.map (Finset.mapEmbedding e).toEmbedding = F := by
    ext A
    constructor
    · intro hA
      obtain ⟨B, hB, hBA⟩ := Finset.mem_map.mp hA
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
      have hCA : C = A := (hEq C hC).symm.trans hBA
      exact hCA ▸ hC
    · intro hA
      exact Finset.mem_map.mpr ⟨_, Finset.mem_image.mpr ⟨A, hA, rfl⟩, hEq A hA⟩
  refine ⟨G, ?_, SunflowerFree.of_map e (hG.symm ▸ hfree), ?_⟩
  · intro A hA
    have hm : A.map e ∈ F := by
      change (Finset.mapEmbedding e).toEmbedding A ∈ F
      rw [← hG]
      exact Finset.mem_map.mpr ⟨A, hA, rfl⟩
    simpa using hF (A.map e) hm
  · simpa only [Finset.card_map] using congrArg Finset.card hG

/-- The bound extends to countable ground types by relabeling points with naturals. -/
theorem card_le_optimalBase_pow_of_countable {α : Type*} [DecidableEq α] [Countable α]
    {r m : ℕ} (hB : BddAbove (baseCandidates r))
    {F : Finset (Finset α)} (hF : Uniform m F) (hfree : SunflowerFree r F) :
    (F.card : ℝ) ≤ optimalBase r ^ m := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
  let e : α ↪ ℕ := ⟨f, hf⟩
  simpa using card_le_optimalBase_pow hB (hF.map e) (hfree.map e)

/-- Over any ground type, only the finitely many points used by the family matter. -/
theorem card_le_optimalBase_pow_of_any {α : Type*} [DecidableEq α]
    {r m : ℕ} (hB : BddAbove (baseCandidates r))
    {F : Finset (Finset α)} (hF : Uniform m F) (hfree : SunflowerFree r F) :
    (F.card : ℝ) ≤ optimalBase r ^ m := by
  obtain ⟨G, hG, hfreeG, hcard⟩ := exists_family_on_used_points hF hfree
  simpa only [hcard] using card_le_optimalBase_pow_of_countable hB hG hfreeG

end Erdos535
