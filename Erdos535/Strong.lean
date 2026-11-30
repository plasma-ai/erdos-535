module

public import Erdos535.Layers
public import Erdos535.Padding
public import Erdos535.Statement
public import Mathlib.Data.Finset.Sum

/-! # The fixed prime-factor-count variant -/

@[expose] public section

open ArithmeticFunction
open scoped Classical Omega

namespace Erdos535

private def exponentTags (a : ℕ) : Finset (ℕ × ℕ) :=
  a.primeFactors.map ⟨fun p => (p, a.factorization p), by
    intro p q h
    exact congrArg Prod.fst h⟩

private theorem mem_exponentTags {a p j : ℕ} :
    (p, j) ∈ exponentTags a ↔ 0 < a.factorization p ∧ j = a.factorization p := by
  rw [exponentTags, Finset.mem_map]
  change (∃ q, q ∈ a.primeFactors ∧ (q, a.factorization q) = (p, j)) ↔ _
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq
    exact ⟨Nat.pos_of_ne_zero hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    refine ⟨p, ?_, rfl, rfl⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact hp.ne'

/-- Encode the initial segment of each valuation and a separate tag for its value. -/
private def taggedLayers (a : ℕ) : Finset ((ℕ × ℕ) ⊕ (ℕ × ℕ)) :=
  (layers a).disjSum (exponentTags a)

private theorem taggedLayers_injOn {A : Finset ℕ} (hA : ∀ a ∈ A, a ≠ 0) :
    Set.InjOn taggedLayers (A : Set ℕ) := by
  intro a ha b hb h
  apply eq_of_layers_eq (hA a ha) (hA b hb)
  simpa only [taggedLayers, Finset.toLeft_disjSum] using congrArg Finset.toLeft h

/-- Counting each prime once gives at most the count with multiplicity. -/
theorem card_primeFactors_le_Omega (a : ℕ) : a.primeFactors.card ≤ Ω a := by
  have hs : a.primeFactors ⊆ (layers a).image Prod.fst := by
    intro p hp
    have hval : a.factorization p ≠ 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    exact Finset.mem_image.mpr ⟨(p, 0), mem_layers.mpr (Nat.pos_of_ne_zero hval), rfl⟩
  rw [← card_layers]
  exact (Finset.card_le_card hs).trans Finset.card_image_le

private theorem card_taggedLayers (a : ℕ) : (taggedLayers a).card ≤ 2 * Ω a := by
  rw [taggedLayers, Finset.card_disjSum, exponentTags, Finset.card_map, card_layers]
  have hcount := card_primeFactors_le_Omega a
  omega

private theorem exists_pair_of_mem_of_three_le_card {S : Finset ℕ} {a : ℕ}
    (ha : a ∈ S) (hS : 3 ≤ S.card) :
    ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h : 1 < (S.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h
  obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb
  obtain ⟨hca, hcS⟩ := Finset.mem_erase.mp hc
  exact ⟨b, hbS, c, hcS, hba.symm, hca.symm, hbc⟩

private theorem exists_strong_tuple {r : ℕ} {S : Finset ℕ}
    (hr : 3 ≤ r) (hS : S.card = r) (hpos : ∀ a ∈ S, 0 < a)
    {K : Finset ((ℕ × ℕ) ⊕ (ℕ × ℕ))}
    (hK : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → taggedLayers a ∩ taggedLayers b = K) :
    ∃ d, 0 < d ∧ (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d) ∧
      ∀ a ∈ S, ∃ b, a = d * b ∧ Nat.gcd b d = 1 := by
  have hthree : 3 ≤ S.card := hS ▸ hr
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let d := Nat.gcd x y
  have hd : 0 < d := Nat.gcd_pos_of_pos_left y (hpos x hx)
  have hpair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.gcd a b = d := by
    intro a ha b hb hab
    apply eq_of_layers_eq (Nat.gcd_pos_of_pos_left b (hpos a ha)).ne' hd.ne'
    rw [layers_gcd (hpos a ha).ne' (hpos b hb).ne']
    change layers a ∩ layers b = layers (Nat.gcd x y)
    rw [layers_gcd (hpos x hx).ne' (hpos y hy).ne']
    ext u
    have h := congrArg (fun F : Finset ((ℕ × ℕ) ⊕ (ℕ × ℕ)) => Sum.inl u ∈ F)
      ((hK a ha b hb hab).trans (hK x hx y hy hxy).symm)
    simpa only [taggedLayers, Finset.mem_inter, Finset.inl_mem_disjSum] using Iff.of_eq h
  have hmin {p a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
      d.factorization p = min (a.factorization p) (b.factorization p) := by
    rw [← hpair a ha b hb hab, Nat.factorization_gcd (hpos a ha).ne' (hpos b hb).ne',
      Finsupp.inf_apply]
  have hcore : ∀ a ∈ S, ∀ p : ℕ, 0 < d.factorization p →
      a.factorization p = d.factorization p := by
    intro a ha p hp
    obtain ⟨b, hb, c, hc, hab, hac, hbc⟩ := exists_pair_of_mem_of_three_le_card ha hthree
    have habmin := hmin (p := p) ha hb hab
    have hacmin := hmin (p := p) ha hc hac
    by_contra hne
    have hbval : b.factorization p = d.factorization p := by omega
    have hcval : c.factorization p = d.factorization p := by omega
    have hbtag : (p, d.factorization p) ∈ exponentTags b :=
      mem_exponentTags.mpr ⟨by omega, hbval.symm⟩
    have hctag : (p, d.factorization p) ∈ exponentTags c :=
      mem_exponentTags.mpr ⟨by omega, hcval.symm⟩
    have htag : Sum.inr (p, d.factorization p) ∈ taggedLayers b ∩ taggedLayers c :=
      Finset.mem_inter.mpr ⟨Finset.inr_mem_disjSum.mpr hbtag, Finset.inr_mem_disjSum.mpr hctag⟩
    rw [hK b hb c hc hbc, ← hK a ha b hb hab] at htag
    have hatag := Finset.inr_mem_disjSum.mp (Finset.mem_inter.mp htag).1
    exact hne (mem_exponentTags.mp hatag).2.symm
  refine ⟨d, hd, fun a ha b hb hab => hpair a ha b hb hab, ?_⟩
  intro a ha
  obtain ⟨b, hb, _, _, hab, _, _⟩ := exists_pair_of_mem_of_three_le_card ha hthree
  have hdiv : d ∣ a := by
    rw [← hpair a ha b hb hab]
    exact Nat.gcd_dvd_left a b
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨q, hq, ?_⟩
  have hqpos : q ≠ 0 := by
    intro hz
    simp [hz] at hq
    exact (hpos a ha).ne' hq
  by_contra hbad
  obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hbad
  have hpd := dvd_trans hpgcd (Nat.gcd_dvd_right q d)
  have hpq := dvd_trans hpgcd (Nat.gcd_dvd_left q d)
  have hpdval := hp.factorization_pos_of_dvd hd.ne' hpd
  have hpqval := hp.factorization_pos_of_dvd hqpos hpq
  have haval := hcore a ha p hpdval
  rw [hq, Nat.factorization_mul hd.ne' hqpos, Finsupp.add_apply] at haval
  omega

/-- A sunflower of prime supports with compatible exponents is a strong gcd tuple. -/
theorem exists_strong_tuple_of_support_sunflower {r : ℕ} {S : Finset ℕ}
    (hr : 3 ≤ r) (hS : S.card = r) (hpos : ∀ a ∈ S, 0 < a)
    (v : ℕ → ℕ) (hval : ∀ a ∈ S, ∀ p ∈ a.primeFactors, a.factorization p = v p)
    {K : Finset ℕ}
    (hK : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.primeFactors ∩ b.primeFactors = K) :
    ∃ d, 0 < d ∧ (S : Set ℕ).Pairwise (fun a b => Nat.gcd a b = d) ∧
      ∀ a ∈ S, ∃ b, a = d * b ∧ Nat.gcd b d = 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  apply exists_strong_tuple hr hS hpos (K := taggedLayers x ∩ taggedLayers y)
  intro a ha b hb hab
  have hpairs (p : ℕ) :
      (p ∈ a.primeFactors ∧ p ∈ b.primeFactors) ↔
        (p ∈ x.primeFactors ∧ p ∈ y.primeFactors) := by
    simpa only [Finset.mem_inter] using Iff.of_eq
      (congrArg (fun F => p ∈ F) ((hK a ha b hb hab).trans (hK x hx y hy hxy).symm))
  have hprime (c p : ℕ) : p ∈ c.primeFactors ↔ 0 < c.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.pos_iff_ne_zero]
  have hleft {c : ℕ} (hc : c ∈ S) (p j : ℕ) :
      Sum.inl (p, j) ∈ taggedLayers c ↔ p ∈ c.primeFactors ∧ j < v p := by
    rw [taggedLayers, Finset.inl_mem_disjSum, mem_layers]
    constructor
    · intro hj
      have hp := (hprime c p).mpr (by omega)
      exact ⟨hp, (hval c hc p hp) ▸ hj⟩
    · rintro ⟨hp, hj⟩
      rwa [hval c hc p hp]
  have hright {c : ℕ} (hc : c ∈ S) (p j : ℕ) :
      Sum.inr (p, j) ∈ taggedLayers c ↔ p ∈ c.primeFactors ∧ j = v p := by
    rw [taggedLayers, Finset.inr_mem_disjSum, mem_exponentTags, ← hprime]
    constructor
    · rintro ⟨hp, hj⟩
      exact ⟨hp, hj.trans (hval c hc p hp)⟩
    · rintro ⟨hp, hj⟩
      exact ⟨hp, hj.trans (hval c hc p hp).symm⟩
  ext w
  rcases w with ⟨p, j⟩ | ⟨p, j⟩
  · simp only [Finset.mem_inter, hleft ha, hleft hb, hleft hx, hleft hy]
    have hp := hpairs p
    tauto
  · simp only [Finset.mem_inter, hright ha, hright hb, hright hx, hright hy]
    have hp := hpairs p
    tauto

/-- An exponential sunflower bound gives an exponential bound for the strong variant.
The tags force each prime in a common gcd to have the same valuation in every member. -/
theorem strong_bound_of_sunflower {r C k : ℕ} (hr : 3 ≤ r)
    (uniform : ∀ (j : ℕ) (β : Type) (F : Finset (Finset β)),
      (∀ B ∈ F, B.card = j) → C ^ j < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset β,
        ∀ B ∈ G, ∀ D ∈ G, B ≠ D → B ∩ D = K)
    (A : Finset ℕ) (hA : AllBigOmega k A)
    (hav : NoConstantPairwiseGcdCoprimeSubsets r A) :
    A.card ≤ (C ^ 2) ^ k := by
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => (hA a ha).1
  have hinj := taggedLayers_injOn (A := A) fun a ha => (hpos a ha).ne'
  by_contra! h
  have hsize : ∀ B ∈ A.image taggedLayers, B.card ≤ 2 * k := by
    intro B hB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hB
    simpa only [(hA a ha).2] using card_taggedLayers a
  have hmany : C ^ (2 * k) < (A.image taggedLayers).card := by
    rwa [Finset.card_image_of_injOn hinj, pow_mul]
  obtain ⟨G, hGA, hG, K, hK⟩ :=
    exists_sunflower_of_card_le uniform (A.image taggedLayers) hsize hmany
  let S := A.filter fun a => taggedLayers a ∈ G
  have hSA : S ⊆ A := Finset.filter_subset _ _
  have hmem {a : ℕ} (ha : a ∈ S) : taggedLayers a ∈ G := (Finset.mem_filter.mp ha).2
  have himage : S.image taggedLayers = G := by
    ext B
    constructor
    · intro hB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hB
      exact hmem ha
    · intro hB
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hGA hB)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hB⟩, rfl⟩
  have hS : S.card = r := by
    rw [← Finset.card_image_of_injOn (hinj.mono hSA : Set.InjOn taggedLayers (S : Set ℕ)),
      himage, hG]
  apply hav S hSA hS
  refine exists_strong_tuple hr hS (fun a ha => hpos a (hSA ha)) (K := K) ?_
  intro a ha b hb hab
  exact hK _ (hmem ha) _ (hmem hb) (fun e => hab (hinj (hSA ha) (hSA hb) e))

end Erdos535
