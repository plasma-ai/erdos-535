module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Erdos535.Lower.PrimeEncoding
public import Erdos535.Lower.PrimeGrowth
public import Erdos535.OptimalBase
public import Erdos535.Statement

/-! # Products of uniform sunflower-free families -/

@[expose] public section

namespace Erdos535

open Finset
open Filter Real
open scoped Topology

section

variable {ι α : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq α]

/-- The embedding of the ground set as the block indexed by `i`. -/
def blockEmbedding (i : ι) : α ↪ ι × α :=
  ⟨Prod.mk i, fun _ _ h => congrArg Prod.snd h⟩

/-- The union of a choice of sets on disjoint, indexed copies of the ground set. -/
def blockUnion (f : ι → Finset α) : Finset (ι × α) :=
  univ.biUnion (fun i => (f i).map (blockEmbedding i))

/-- Membership in an indexed block is membership in the set chosen for that index. -/
@[simp]
theorem mem_blockUnion {f : ι → Finset α} {i : ι} {a : α} :
    (i, a) ∈ blockUnion f ↔ a ∈ f i := by
  constructor
  · intro ha
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp ha
    obtain ⟨b, hb, heq⟩ := mem_map.mp hj
    change (j, b) = (i, a) at heq
    injection heq with hji hba
    simpa [hji, hba] using hb
  · intro ha
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_map.mpr ⟨a, ha, rfl⟩⟩

/-- The disjoint union records the choices in every block. -/
theorem blockUnion_injective : Function.Injective (blockUnion (ι := ι) (α := α)) := by
  intro f g h
  funext i
  ext a
  rw [← mem_blockUnion (f := f), ← mem_blockUnion (f := g), h]

/-- A union of equal-sized disjoint blocks has their common size times their count. -/
theorem card_blockUnion {f : ι → Finset α} {m : ℕ}
    (hm : ∀ i, (f i).card = m) :
    (blockUnion f).card = Fintype.card ι * m := by
  unfold blockUnion
  rw [card_biUnion]
  · simp [hm]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    rintro ⟨l, a⟩ hi hj
    obtain ⟨b, _, hbi⟩ := mem_map.mp hi
    obtain ⟨c, _, hcj⟩ := mem_map.mp hj
    exact hij ((congrArg Prod.fst hbi).trans (congrArg Prod.fst hcj).symm)

private def blockSection (K : Finset (ι × α)) (i : ι) : Finset α :=
  (K.filter (fun x => x.1 = i)).image Prod.snd

omit [Fintype ι] in
@[simp]
private theorem mem_blockSection {K : Finset (ι × α)} {i : ι} {a : α} :
    a ∈ blockSection K i ↔ (i, a) ∈ K := by
  constructor
  · intro ha
    obtain ⟨⟨j, b⟩, hb, heq⟩ := mem_image.mp ha
    obtain ⟨hbK, hji⟩ := mem_filter.mp hb
    change j = i at hji
    change b = a at heq
    simpa [hji, heq] using hbK
  · intro ha
    exact mem_image.mpr ⟨(i, a), mem_filter.mpr ⟨ha, rfl⟩, rfl⟩

private theorem section_eq_of_inter {u v : ι → Finset α}
    {K : Finset (ι × α)} (h : blockUnion u ∩ blockUnion v = K) (i : ι) :
    u i ∩ v i = blockSection K i := by
  ext a
  rw [mem_blockSection, ← h]
  simp

end

variable {α : Type*} [DecidableEq α]

/-- The family of all unions of one member in each of t disjoint blocks. -/
def uniformBlockProduct (F : Finset (Finset α)) (t : ℕ) :
    Finset (Finset (Fin t × α)) :=
  univ.image (fun w : Fin t → ↥F => blockUnion (fun i => (w i).val))

private theorem wordUnion_injective {F : Finset (Finset α)} {t : ℕ} :
    Function.Injective (fun w : Fin t → ↥F => blockUnion (fun i => (w i).val)) := by
  intro u v h
  have hv : (fun i => (u i).val) = fun i => (v i).val :=
    blockUnion_injective h
  exact funext (fun i => Subtype.ext (congrFun hv i))

/-- The choices in the `t` blocks are independent, so their counts multiply. -/
theorem card_uniformBlockProduct (F : Finset (Finset α)) (t : ℕ) :
    (uniformBlockProduct F t).card = F.card ^ t := by
  rw [uniformBlockProduct, card_image_of_injective _ wordUnion_injective]
  simp

/-- A union of `t` choices of size `m` has size `m * t`. -/
theorem card_mem_uniformBlockProduct {F : Finset (Finset α)} {t m : ℕ}
    (hF : ∀ A ∈ F, A.card = m)
    {B : Finset (Fin t × α)} (hB : B ∈ uniformBlockProduct F t) :
    B.card = m * t := by
  obtain ⟨w, _, rfl⟩ := mem_image.mp hB
  simpa [Nat.mul_comm] using card_blockUnion (fun i => hF (w i).val (w i).property)

/-- A product of copies of a uniform sunflower-free family is sunflower-free. -/
theorem uniformBlockProduct_free {F : Finset (Finset α)} {r t m : ℕ}
    (hr : 2 ≤ r) (hF : ∀ A ∈ F, A.card = m)
    (hfree : ∀ G ⊆ F, G.card = r →
      ¬ ∃ K, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K)
    (G : Finset (Finset (Fin t × α))) (hGF : G ⊆ uniformBlockProduct F t)
    (hGr : G.card = r) :
    ¬ ∃ K, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  rintro ⟨K, hK⟩
  let encode (w : Fin t → ↥F) := blockUnion (fun i => (w i).val)
  have hencode : Function.Injective encode := wordUnion_injective
  let W : Finset (Fin t → ↥F) := univ.filter (fun w => encode w ∈ G)
  have hWmem (w : Fin t → ↥F) : w ∈ W ↔ encode w ∈ G := by simp [W]
  have hWG : W.image encode = G := by
    ext A
    constructor
    · intro hA
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hA
      exact (hWmem w).mp hw
    · intro hA
      obtain ⟨w, _, hw⟩ := mem_image.mp (hGF hA)
      have hw' : encode w = A := hw
      exact mem_image.mpr ⟨w, (hWmem w).mpr (by simpa only [hw'] using hA), hw'⟩
  have hWr : W.card = r := by
    rw [← card_image_of_injective W hencode, hWG, hGr]
  have hsections {u v : Fin t → ↥F} (hu : u ∈ W) (hv : v ∈ W) (huv : u ≠ v)
      (i : Fin t) : (u i).val ∩ (v i).val = blockSection K i :=
    section_eq_of_inter (hK _ ((hWmem u).mp hu) _ ((hWmem v).mp hv)
      (fun heq => huv (hencode heq))) i
  have hconstant (i : Fin t) (u : Fin t → ↥F) (hu : u ∈ W)
      (v : Fin t → ↥F) (hv : v ∈ W) : u i = v i := by
    let project (w : Fin t → ↥F) := (w i).val
    by_cases hinj : Set.InjOn project (W : Set (Fin t → ↥F))
    · exfalso
      let H := W.image project
      have hHF : H ⊆ F := by
        intro A hA
        obtain ⟨w, _, rfl⟩ := mem_image.mp hA
        exact (w i).property
      have hHr : H.card = r := (card_image_of_injOn hinj).trans hWr
      apply hfree H hHF hHr
      refine ⟨blockSection K i, ?_⟩
      intro A hA B hB hAB
      obtain ⟨u', hu', rfl⟩ := mem_image.mp hA
      obtain ⟨v', hv', rfl⟩ := mem_image.mp hB
      exact hsections hu' hv' (fun heq => hAB (congrArg project heq)) i
    · simp only [Set.InjOn] at hinj
      push Not at hinj
      obtain ⟨x, hx, y, hy, hxy, hne⟩ := hinj
      have hcore : blockSection K i = project x := by
        have h := hsections hx hy hne i
        change project x ∩ project y = _ at h
        simpa [← hxy] using h.symm
      have hto (z : Fin t → ↥F) (hz : z ∈ W) : project x = project z := by
        by_cases hxz : x = z
        · exact congrArg project hxz
        · have hinter : project x ∩ project z = project x :=
            (hsections hx hz hxz i).trans hcore
          apply eq_of_subset_of_card_le (inter_eq_left.mp hinter)
          exact le_of_eq ((hF (project z) (z i).property).trans
            (hF (project x) (x i).property).symm)
      exact Subtype.ext ((hto u hu).symm.trans (hto v hv))
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < W.card)
  exact huv (funext (fun i => hconstant i u hu v hv))

/-- The prime-labeled block construction gives a lower bound for the equal-gcd function. -/
theorem pow_card_le_f_of_prime_cutoff [Fintype α] {F : Finset (Finset α)}
    {r m t X N : ℕ} (hr : 2 ≤ r) (hF : ∀ A ∈ F, A.card = m)
    (hfree : ∀ G ⊆ F, G.card = r →
      ¬ ∃ K, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K)
    (hcard : Fintype.card α * t ≤ X.primesLE.card) (hN : X ^ (m * t) ≤ N) :
    F.card ^ t ≤ f r N := by
  classical
  have hcard' : Fintype.card (Fin t × α) ≤ X.primesLE.card := by
    simpa [Nat.mul_comm] using hcard
  obtain ⟨p, hp⟩ := Function.Embedding.exists_of_card_le_finset hcard'
  have hpPrime (x : Fin t × α) : (p x).Prime :=
    (Nat.mem_primesLE.mp (hp ⟨x, rfl⟩)).2
  let B := uniformBlockProduct F t
  let A := B.image (primeProduct p)
  have hAcard : A.card = F.card ^ t := by
    change (B.image (primeProduct p)).card = F.card ^ t
    rw [card_image_of_injective _ (primeProduct_injective p.injective hpPrime),
      card_uniformBlockProduct]
  have hbound : A ⊆ Icc 1 (X ^ (m * t)) :=
    image_primeProduct_subset_Icc hpPrime (fun x => (Nat.mem_primesLE.mp (hp ⟨x, rfl⟩)).1)
      (fun _ h => card_mem_uniformBlockProduct hF h)
  have hA : A ⊆ Icc 1 N := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (hbound ha)
    exact mem_Icc.mpr ⟨h₁, h₂.trans hN⟩
  have hAgcd := image_primeProduct_noConstantPairwiseGcd p.injective hpPrime
    (uniformBlockProduct_free hr hF hfree)
  unfold f
  refine le_csSup ?_ ⟨A, hA, hAgcd, hAcard⟩
  refine ⟨N, ?_⟩
  rintro k ⟨A', hA', _, rfl⟩
  simpa using card_le_card hA'

/-- A block lower bound with floor rounding gives the normalized logarithmic
lower bound, because the loss of one block has vanishing normalized cost. -/
theorem eventually_normalized_lower_of_block_bound {r m b : ℕ}
    (hm : 0 < m) (hb : 0 < b) {δ q : ℝ}
    (hq : q < (1 - δ) * log (b : ℝ) / (m : ℝ))
    (hblock : ∀ᶠ N : ℕ in atTop,
      b ^ ⌊(1 - δ) * log (N : ℝ) / ((m : ℝ) * log (log (N : ℝ)))⌋₊ ≤ f r N) :
    ∀ᶠ N : ℕ in atTop,
      q < log (f r N : ℝ) * log (log (N : ℝ)) / log (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun N : ℕ => log (log (N : ℝ)) / log (N : ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have hsmall : ∀ᶠ N : ℕ in atTop,
      log (b : ℝ) * (log (log (N : ℝ)) / log (N : ℝ)) <
        (1 - δ) * log (b : ℝ) / (m : ℝ) - q := by
    have ht : Tendsto (fun N : ℕ => log (b : ℝ) *
        (log (log (N : ℝ)) / log (N : ℝ))) atTop (𝓝 0) := by
      simpa using hratio.const_mul (log (b : ℝ))
    exact ht.eventually (gt_mem_nhds (sub_pos.mpr hq))
  filter_upwards [hblock, hlog.eventually (eventually_gt_atTop 1), hsmall] with N hN hL hε
  let L := log (N : ℝ)
  let x := (1 - δ) * L / ((m : ℝ) * log L)
  let t := ⌊x⌋₊
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL' : 0 < L := zero_lt_one.trans hL
  have hlogL : 0 < log L := log_pos hL
  have hg : 0 ≤ log L / L := (div_pos hlogL hL').le
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hlogb : 0 ≤ log (b : ℝ) :=
    log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt hb))
  have hfloor : x - 1 ≤ (t : ℝ) := sub_le_iff_le_add.mpr (Nat.lt_floor_add_one x).le
  have hpow : (b : ℝ) ^ t ≤ (f r N : ℝ) := by exact_mod_cast hN
  have hlogpow : (t : ℝ) * log (b : ℝ) ≤ log (f r N : ℝ) := by
    rw [← log_pow]
    exact log_le_log (pow_pos hb' _) hpow
  calc
    q < (1 - δ) * log (b : ℝ) / (m : ℝ) - log (b : ℝ) * (log L / L) := by
      linarith
    _ = (x - 1) * log (b : ℝ) * (log L / L) := by
      dsimp [x]
      field_simp [hm'.ne', hL'.ne', hlogL.ne']
    _ ≤ (t : ℝ) * log (b : ℝ) * (log L / L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfloor hlogb) hg
    _ ≤ log (f r N : ℝ) * (log L / L) :=
      mul_le_mul_of_nonneg_right hlogpow hg
    _ = _ := by rw [mul_div_assoc]

/-- Every number below the logarithm of the optimal base is eventually
below the normalized logarithm of the equal-gcd extremal function. -/
theorem eventually_normalizedLog_gt {r : ℕ} (hr : 3 ≤ r)
    (hB : BddAbove (baseCandidates r)) {q : ℝ} (hq : q < log (optimalBase r)) :
    ∀ᶠ N : ℕ in atTop,
      q < log (f r N : ℝ) * log (log (N : ℝ)) / log (N : ℝ) := by
  classical
  let q' := max q 0
  have hbase : 1 < optimalBase r :=
    (by norm_num : (1 : ℝ) < 2).trans_le (two_le_optimalBase hr hB)
  have hq' : q' < log (optimalBase r) := max_lt_iff.mpr ⟨hq, log_pos hbase⟩
  have hExp : exp q' < optimalBase r := by
    calc
      exp q' < exp (log (optimalBase r)) := exp_lt_exp.mpr hq'
      _ = optimalBase r := exp_log (zero_lt_one.trans hbase)
  obtain ⟨m, hm, F, hF, hfree, hFlt⟩ := exists_family_of_lt_optimalBase hr hExp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hFpos : 0 < F.card := by
    by_contra! hzero
    have hz : F.card = 0 := by omega
    rw [hz, Nat.cast_zero, zero_rpow (by positivity)] at hFlt
    exact (exp_pos q').not_gt hFlt
  have hFpos' : (0 : ℝ) < F.card := by exact_mod_cast hFpos
  have haF : q' < log (F.card : ℝ) / (m : ℝ) := by
    have h := log_lt_log (exp_pos q') hFlt
    rw [log_exp, log_rpow hFpos'] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  obtain ⟨H, hH, hHfree, hHcard⟩ := exists_family_on_used_points hF hfree
  let a := log (H.card : ℝ) / (m : ℝ)
  have hqa : q' < a := by simpa only [a, hHcard] using haF
  have hq'₀ : 0 ≤ q' := le_max_right _ _
  have ha : 0 < a := hq'₀.trans_lt hqa
  let δ := (a - q') / (2 * a)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hqa) (by positivity)
  have hδ₁ : δ < 1 := (div_lt_one (by positivity : 0 < 2 * a)).mpr (by linarith)
  have hδmul : δ * a = (a - q') / 2 := by
    dsimp [δ]
    field_simp [ha.ne']
  have hqδ : q < (1 - δ) * log (H.card : ℝ) / (m : ℝ) := by
    calc
      q ≤ q' := le_max_left _ _
      _ < (1 - δ) * a := by nlinarith only [hqa, hδmul]
      _ = _ := by
        change (1 - δ) * (log (H.card : ℝ) / (m : ℝ)) = _
        rw [mul_div_assoc]
  have hHpos : 0 < H.card := by simpa only [hHcard] using hFpos
  apply eventually_normalized_lower_of_block_bound hm hHpos hqδ
  filter_upwards
    [eventually_lowerPrimeCutoff (Fintype.card ↥(F.biUnion id)) m hm hδ hδ₁]
    with N hN
  simpa only [lowerBlockCount] using
    pow_card_le_f_of_prime_cutoff (by omega : 2 ≤ r) hH hHfree hN.1 hN.2

end Erdos535
