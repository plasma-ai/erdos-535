module

public import Erdos535.Statement
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Infinite

/-! # Disjoint-prime products for the coprime-quotient variant -/

@[expose] public section

noncomputable section

namespace Erdos535

open ArithmeticFunction
open scoped Classical Omega

private def blockPrime (i : ℕ) : ℕ ↪ ℕ where
  toFun p := Nat.nth Nat.Prime (2 * p + i)
  inj' := by
    intro p q h
    have he := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega

private theorem blockPrime_prime (i p : ℕ) : (blockPrime i p).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private theorem blockPrime_ne (p q : ℕ) : blockPrime 0 p ≠ blockPrime 1 q := by
  intro h
  change Nat.nth Nat.Prime (2 * p + 0) = Nat.nth Nat.Prime (2 * q + 1) at h
  have he := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  omega

private def pairFactors (z : ℕ × ℕ) : ℕ →₀ ℕ :=
  z.1.factorization.embDomain (blockPrime 0) + z.2.factorization.embDomain (blockPrime 1)

private theorem pairFactors_prime (z : ℕ × ℕ) (p : ℕ) (hp : p ∈ (pairFactors z).support) :
    p.Prime := by
  have h := Finset.mem_union.mp (Finsupp.support_add hp)
  rcases h with h | h
  · rw [Finsupp.support_embDomain] at h
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp h
    exact blockPrime_prime 0 q
  · rw [Finsupp.support_embDomain] at h
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp h
    exact blockPrime_prime 1 q

private def pairNumber (z : ℕ × ℕ) : ℕ :=
  (Nat.factorizationEquiv.symm ⟨pairFactors z, pairFactors_prime z⟩).val

private theorem pairNumber_pos (z : ℕ × ℕ) : 0 < pairNumber z :=
  (Nat.factorizationEquiv.symm ⟨pairFactors z, pairFactors_prime z⟩).prop

private theorem pairNumber_factorization (z : ℕ × ℕ) :
    (pairNumber z).factorization = pairFactors z :=
  congrArg Subtype.val
    (Nat.factorizationEquiv.apply_symm_apply ⟨pairFactors z, pairFactors_prime z⟩)

private theorem pairNumber_left (z : ℕ × ℕ) (p : ℕ) :
    (pairNumber z).factorization (blockPrime 0 p) = z.1.factorization p := by
  rw [pairNumber_factorization, pairFactors, Finsupp.add_apply, Finsupp.embDomain_apply_self,
    Finsupp.embDomain_of_notMem_range]
  · simp
  · rintro ⟨q, hq⟩
    exact blockPrime_ne p q hq.symm

private theorem pairNumber_right (z : ℕ × ℕ) (p : ℕ) :
    (pairNumber z).factorization (blockPrime 1 p) = z.2.factorization p := by
  rw [pairNumber_factorization, pairFactors, Finsupp.add_apply, Finsupp.embDomain_apply_self,
    Finsupp.embDomain_of_notMem_range]
  · simp
  · rintro ⟨q, hq⟩
    exact blockPrime_ne q p hq

private theorem pairNumber_omega (z : ℕ × ℕ) :
    Ω (pairNumber z) = Ω z.1 + Ω z.2 := by
  rw [cardFactors_eq_sum_factorization, pairNumber_factorization, pairFactors,
    Finsupp.sum_add_index' (h := fun _ e => e) (by simp) (by simp)]
  simp only [Finsupp.sum_embDomain, ← cardFactors_eq_sum_factorization]

private theorem factorization_min {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (Nat.gcd a b).factorization p = min (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_gcd ha hb, Finsupp.inf_apply]

private theorem core_factorization {a d q p : ℕ} (ha : a = d * q)
    (hc : Nat.gcd q d = 1) (hp : 0 < d.factorization p) :
    a.factorization p = d.factorization p := by
  rw [ha]
  have hcop : Nat.Coprime q d := hc
  exact Nat.factorization_eq_of_coprime_left hcop.symm
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (Finsupp.mem_support_iff.mpr hp.ne'))

private theorem exists_coprime_quotient {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (hdiv : d ∣ a)
    (hcore : ∀ p, 0 < d.factorization p → a.factorization p = d.factorization p) :
    ∃ q, a = d * q ∧ Nat.gcd q d = 1 := by
  obtain ⟨q, hq⟩ := hdiv
  have hq0 := right_ne_zero_of_mul (hq ▸ ha.ne')
  refine ⟨q, hq, (Nat.disjoint_primeFactors hq0 hd.ne').mp ?_⟩
  rw [Finset.disjoint_left]
  intro p hpq hpd
  have hqv := Finsupp.mem_support_iff.mp (show p ∈ q.factorization.support from hpq)
  have hdv := Finsupp.mem_support_iff.mp (show p ∈ d.factorization.support from hpd)
  have hv := hcore p (Nat.pos_of_ne_zero hdv)
  rw [hq, Nat.factorization_mul hd.ne' hq0, Finsupp.add_apply] at hv
  omega

private theorem eq_of_dvd_of_omega_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ∣ b)
    (he : Ω a = Ω b) : a = b := by
  obtain ⟨q, hq⟩ := h
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hb.ne' hq
  rw [hq, cardFactors_mul ha.ne' hq0] at he
  have hq1 : q = 1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp (by omega)).resolve_left hq0
  rw [hq, hq1, mul_one]

/-- A projection of a strong tuple on one prime block is constant: if it has
a repeat its common gcd and total multiplicity force equality everywhere,
and if it has no repeat it contradicts admissibility in that block. -/
private theorem projection_constant {α : Type} [DecidableEq α] {r k : ℕ} {A : Finset ℕ}
    (hA : AllBigOmega k A) (hav : NoConstantPairwiseGcdCoprimeSubsets r A)
    (T : Finset α) (hT : T.card = r) (project : α → ℕ) (hmem : ∀ x ∈ T, project x ∈ A)
    (core : ℕ → ℕ)
    (hmin : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ p,
      min ((project x).factorization p) ((project y).factorization p) = core p)
    (hcore : ∀ x ∈ T, ∀ p, 0 < core p → (project x).factorization p = core p) :
    ∀ x ∈ T, ∀ y ∈ T, project x = project y := by
  intro x hx y hy
  by_contra hxy
  have hxy' : x ≠ y := fun e => hxy (congrArg project e)
  have hpos (u : α) (hu : u ∈ T) : 0 < project u := (hA _ (hmem u hu)).1
  let d := Nat.gcd (project x) (project y)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (hpos x hx)
  have hdcore (p : ℕ) : d.factorization p = core p := by
    rw [factorization_min (hpos x hx).ne' (hpos y hy).ne']
    exact hmin x hx y hy hxy' p
  have hpairs (u : α) (hu : u ∈ T) (v : α) (hv : v ∈ T) (huv : u ≠ v) :
      Nat.gcd (project u) (project v) = d := by
    apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (hpos u hu)).ne' hd.ne'
    intro p
    rw [factorization_min (hpos u hu).ne' (hpos v hv).ne', hdcore]
    exact hmin u hu v hv huv p
  have hdiv (u : α) (hu : u ∈ T) : d ∣ project u := by
    by_cases hux : u = x
    · rw [hux]
      exact Nat.gcd_dvd_left _ _
    · rw [← hpairs u hu x hx hux]
      exact Nat.gcd_dvd_left _ _
  by_cases hinj : Set.InjOn project (T : Set α)
  · let U := T.image project
    have hUA : U ⊆ A := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      exact hmem u hu
    have hU : U.card = r := (Finset.card_image_of_injOn hinj).trans hT
    refine hav U hUA hU ⟨d, hd, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      exact hpairs u hu v hv (fun e => hab (congrArg project e))
    · intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      refine exists_coprime_quotient (hpos u hu) hd (hdiv u hu) ?_
      intro p hp
      exact (hcore u hu p (hdcore p ▸ hp)).trans (hdcore p).symm
  · simp only [Set.InjOn, Finset.mem_coe, Classical.not_forall] at hinj
    obtain ⟨u, hu, v, hv, he, hne⟩ := hinj
    have hed : project u = d := by
      rw [← hpairs u hu v hv hne, ← he, Nat.gcd_self]
    have heq (z : α) (hz : z ∈ T) : project u = project z :=
      eq_of_dvd_of_omega_eq (hpos u hu) (hpos z hz) (hed ▸ hdiv z hz)
        ((hA _ (hmem u hu)).2.trans (hA _ (hmem z hz)).2.symm)
    exact hxy ((heq x hx).symm.trans (heq y hy))

/-- The disjoint-prime Cartesian product preserves strong admissibility. -/
theorem strong_product {r k l : ℕ} (hr : 3 ≤ r)
    (A B : Finset ℕ) (hA : AllBigOmega k A) (hB : AllBigOmega l B)
    (havA : NoConstantPairwiseGcdCoprimeSubsets r A)
    (havB : NoConstantPairwiseGcdCoprimeSubsets r B) :
    ∃ D : Finset ℕ, AllBigOmega (k + l) D ∧
      NoConstantPairwiseGcdCoprimeSubsets r D ∧ D.card = A.card * B.card := by
  let P := A ×ˢ B
  have hinj : Set.InjOn pairNumber (P : Set (ℕ × ℕ)) := by
    intro x hx y hy h
    obtain ⟨hxA, hxB⟩ := Finset.mem_product.mp hx
    obtain ⟨hyA, hyB⟩ := Finset.mem_product.mp hy
    apply Prod.ext
    · apply Nat.eq_of_factorization_eq (Nat.ne_of_gt (hA _ hxA).1)
        (Nat.ne_of_gt (hA _ hyA).1)
      intro p
      rw [← pairNumber_left x p, ← pairNumber_left y p, h]
    · apply Nat.eq_of_factorization_eq (Nat.ne_of_gt (hB _ hxB).1)
        (Nat.ne_of_gt (hB _ hyB).1)
      intro p
      rw [← pairNumber_right x p, ← pairNumber_right y p, h]
  refine ⟨P.image pairNumber, ?_, ?_,
    (Finset.card_image_of_injOn hinj).trans (Finset.card_product A B)⟩
  · intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hzA, hzB⟩ := Finset.mem_product.mp hz
    exact ⟨pairNumber_pos z, by rw [pairNumber_omega, (hA _ hzA).2, (hB _ hzB).2]⟩
  intro S hS hrS hbad
  obtain ⟨d, hd, hgcd, hquot⟩ := hbad
  let T := P.filter (fun z => pairNumber z ∈ S)
  have hP {z : ℕ × ℕ} (hz : z ∈ T) : z ∈ P := (Finset.mem_filter.mp hz).1
  have hmem {z : ℕ × ℕ} (hz : z ∈ T) : pairNumber z ∈ S := (Finset.mem_filter.mp hz).2
  have hIm : T.image pairNumber = S := by
    ext n
    constructor
    · rintro hn
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
      exact hmem hz
    · intro hn
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hS hn)
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hn⟩, rfl⟩
  have hinjT : Set.InjOn pairNumber (T : Set (ℕ × ℕ)) := hinj.mono fun _ hz => hP hz
  have hT : T.card = r :=
    (Finset.card_image_of_injOn hinjT).symm.trans ((congrArg Finset.card hIm).trans hrS)
  have hmin (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hxy : x ≠ y) (p : ℕ) :
      min ((pairNumber x).factorization p) ((pairNumber y).factorization p) =
        d.factorization p := by
    rw [← factorization_min (pairNumber_pos x).ne' (pairNumber_pos y).ne',
      hgcd (hmem hx) (hmem hy) (fun e => hxy (hinjT hx hy e))]
  have hcore (x) (hx : x ∈ T) (p : ℕ) (hp : 0 < d.factorization p) :
      (pairNumber x).factorization p = d.factorization p := by
    obtain ⟨q, he, hc⟩ := hquot _ (hmem hx)
    exact core_factorization he hc hp
  have hLeft := projection_constant hA havA T hT Prod.fst
    (fun z hz => (Finset.mem_product.mp (hP hz)).1)
    (fun p => d.factorization (blockPrime 0 p))
    (fun x hx y hy hxy p => by
      simpa only [pairNumber_left] using hmin x hx y hy hxy (blockPrime 0 p))
    (fun x hx p hp => by
      simpa only [pairNumber_left] using hcore x hx (blockPrime 0 p) hp)
  have hRight := projection_constant hB havB T hT Prod.snd
    (fun z hz => (Finset.mem_product.mp (hP hz)).2)
    (fun p => d.factorization (blockPrime 1 p))
    (fun x hx y hy hxy p => by
      simpa only [pairNumber_right] using hmin x hx y hy hxy (blockPrime 1 p))
    (fun x hx p hp => by
      simpa only [pairNumber_right] using hcore x hx (blockPrime 1 p) hp)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  exact hxy (Prod.ext (hLeft x hx y hy) (hRight x hx y hy))

/-- Repeat the Cartesian product on fresh prime blocks. -/
theorem strong_amplify {r k : ℕ} (hr : 3 ≤ r) (A : Finset ℕ) (hA : AllBigOmega k A)
    (hav : NoConstantPairwiseGcdCoprimeSubsets r A) (t : ℕ) :
    ∃ B : Finset ℕ, AllBigOmega (t * k) B ∧
      NoConstantPairwiseGcdCoprimeSubsets r B ∧ B.card = A.card ^ t := by
  induction t with
  | zero =>
    refine ⟨{1}, ?_, ?_, by simp⟩
    · intro a ha
      rw [Finset.mem_singleton.mp ha]
      simp
    · intro S hS hSr _
      have hle := Finset.card_le_card hS
      simp at hle
      omega
  | succ t ih =>
    obtain ⟨B, hB, hBav, hBcard⟩ := ih
    obtain ⟨D, hD, hDav, hDcard⟩ := strong_product hr B A hB hA hBav hav
    exact ⟨D, by simpa only [Nat.succ_mul] using hD, hDav, by rw [hDcard, hBcard, pow_succ]⟩

/-- Repetition on disjoint prime blocks removes any linear factor from a
uniform exponential upper bound. -/
theorem strong_bound_of_polynomial_bound {r k : ℕ} (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c)
    (hpoly : ∀ j B, AllBigOmega j B → NoConstantPairwiseGcdCoprimeSubsets r B →
      (B.card : ℝ) ≤ ((j : ℝ) + 1) * c ^ j)
    (A : Finset ℕ) (hA : AllBigOmega k A)
    (hav : NoConstantPairwiseGcdCoprimeSubsets r A) : (A.card : ℝ) ≤ c ^ k := by
  by_contra! hbad
  let q := (A.card : ℝ) / c ^ k
  have hq : 1 < q := (one_lt_div (pow_pos hc k)).2 hbad
  have hupper (t : ℕ) : q ^ t ≤ (t : ℝ) * k + 1 := by
    obtain ⟨B, hB, havB, hBcard⟩ := strong_amplify hr A hA hav t
    change ((A.card : ℝ) / c ^ k) ^ t ≤ _
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hc k) t), ← pow_mul, Nat.mul_comm k t]
    simpa only [hBcard, Nat.cast_pow, Nat.cast_mul] using hpoly (t * k) B hB havB
  have hlimit : Filter.Tendsto (fun t : ℕ => ((t : ℝ) * k + 1) / q ^ t)
      Filter.atTop (nhds 0) := by
    have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hq).const_mul (k : ℝ)).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 hq)
    convert ht using 1
    · ext n
      simp only [pow_one, pow_zero, div_eq_mul_inv]
      ring
    · simp
  obtain ⟨t, ht⟩ := (hlimit.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)).exists
  exact (not_lt_of_ge (hupper t))
    (by simpa using (div_lt_iff₀ (pow_pos (lt_trans zero_lt_one hq) t)).mp ht)

end Erdos535
