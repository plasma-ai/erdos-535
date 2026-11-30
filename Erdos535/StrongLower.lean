module

public import Erdos535.CompositionCount
public import Erdos535.Lower.PrimeEncoding
public import Erdos535.OptimalBase
public import Erdos535.Statement
public import Mathlib.Data.Nat.Nth

/-! # The exponent-composition construction for the strong variant -/

@[expose] public section

namespace Erdos535

open ArithmeticFunction
open scoped Omega

private noncomputable def primeLabel : ℕ → ℕ := Nat.nth Nat.Prime

private theorem primeLabel_injective : Function.Injective primeLabel :=
  Nat.nth_injective Nat.infinite_setOfPred_prime

private theorem primeLabel_prime (p : ℕ) : (primeLabel p).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime p

private noncomputable def extendExponent (S : Finset ℕ) (e : S → ℕ) (p : ℕ) : ℕ :=
  if hp : p ∈ S then e ⟨p, hp⟩ else 0

private noncomputable def encode (S : Finset ℕ) (e : S → ℕ) : ℕ :=
  primePowerProduct primeLabel S (extendExponent S e)

private theorem encode_pos (S : Finset ℕ) (e : S → ℕ) : 0 < encode S e :=
  primePowerProduct_pos primeLabel_prime S (extendExponent S e)

private theorem encode_factorization_at (S : Finset ℕ) (e : S → ℕ) (p : S) :
    (encode S e).factorization (primeLabel p) = e p := by
  classical
  simpa [encode, extendExponent, p.property] using
    (primePowerProduct_factorization_at primeLabel_injective primeLabel_prime S
      (extendExponent S e) p)

private theorem encode_primeFactors {S : Finset ℕ} {e : S → ℕ} (he : ∀ p, 0 < e p) :
    (encode S e).primeFactors = S.image primeLabel := by
  classical
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  by_cases hq : q ∈ Set.range primeLabel
  · obtain ⟨p, rfl⟩ := hq
    by_cases hp : p ∈ S
    · have hfac := encode_factorization_at S e ⟨p, hp⟩
      exact iff_of_true (hfac ▸ (he ⟨p, hp⟩).ne') (Finset.mem_image_of_mem _ hp)
    · have hz : (encode S e).factorization (primeLabel p) = 0 := by
        simpa [encode, hp] using
          (primePowerProduct_factorization_at primeLabel_injective primeLabel_prime S
            (extendExponent S e) p)
      refine iff_of_false (not_not_intro hz) ?_
      intro h
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp h
      exact hp (primeLabel_injective hab ▸ ha)
  · rw [encode, primePowerProduct_factorization_outside primeLabel_prime _ _ hq]
    exact iff_of_false (not_not_intro rfl) (fun h => by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h
      exact hq ⟨p, hp⟩)

private theorem cardFactors_primePowerProduct (S : Finset ℕ) (e : ℕ → ℕ) :
    Ω (primePowerProduct primeLabel S e) = ∑ p ∈ S, e p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [primePowerProduct]
  | @insert p S hp ih =>
    rw [primePowerProduct, Finset.prod_insert hp]
    change Ω (primeLabel p ^ e p * primePowerProduct primeLabel S e) = _
    rw [cardFactors_mul
      (pow_ne_zero _ (primeLabel_prime p).ne_zero)
      (primePowerProduct_pos primeLabel_prime S e).ne',
      cardFactors_apply_prime_pow (primeLabel_prime p), Finset.sum_insert hp]
    exact congrArg (e p + ·) ih

private theorem cardFactors_encode (S : Finset ℕ) (e : S → ℕ) :
    Ω (encode S e) = ∑ p, e p := by
  classical
  rw [encode, cardFactors_primePowerProduct, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun p _ => dite_eq_left p.property

private abbrev Configuration (F : Finset (Finset ℕ)) := Σ S : ↥F, S.val → ℕ

private noncomputable def configurations (F : Finset (Finset ℕ)) (k : ℕ) :
    Finset (Configuration F) :=
  Finset.univ.sigma fun S => positiveAssignments k S.val

private theorem mem_configurations {F : Finset (Finset ℕ)} {k : ℕ}
    {x : Configuration F} (hx : x ∈ configurations F k) :
    (∀ p, 0 < x.2 p) ∧ ∑ p, x.2 p = k :=
  mem_positiveAssignments.mp ((Finset.mem_sigma.mp hx).2)

private noncomputable def value {F : Finset (Finset ℕ)} (x : Configuration F) : ℕ :=
  encode x.1.val x.2

private theorem value_injOn (F : Finset (Finset ℕ)) (k : ℕ) :
    Set.InjOn value (configurations F k : Set (Configuration F)) := by
  intro x hx y hy hval
  have hS : x.1 = y.1 := by
    apply Subtype.ext
    exact Finset.image_injective primeLabel_injective (by
      rw [← encode_primeFactors (mem_configurations hx).1,
        ← encode_primeFactors (mem_configurations hy).1]
      exact congrArg Nat.primeFactors hval)
  cases x with
  | mk S a =>
    cases y with
    | mk T b =>
      change S = T at hS
      subst T
      have hab : a = b := by
        funext p
        simpa only [value, encode_factorization_at] using
          congrArg (fun n => n.factorization (primeLabel p)) hval
      exact congrArg (Sigma.mk S) hab

private theorem primeLabel_dvd_value {F : Finset (Finset ℕ)} {k : ℕ}
    {x : Configuration F} (hx : x ∈ configurations F k) (p : ℕ) :
    primeLabel p ∣ value x ↔ p ∈ x.1.val := by
  classical
  change primeLabel p ∣ encode x.1.val x.2 ↔ p ∈ x.1.val
  constructor
  · intro hdvd
    have hmem := (Nat.mem_primeFactors_of_ne_zero (encode_pos _ _).ne').mpr
      ⟨primeLabel_prime p, hdvd⟩
    rw [encode_primeFactors (mem_configurations hx).1] at hmem
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hmem
    exact primeLabel_injective he ▸ hq
  · intro h
    apply Nat.dvd_of_mem_primeFactors
    rw [encode_primeFactors (mem_configurations hx).1]
    exact Finset.mem_image_of_mem _ h

private theorem eq_common_of_primeFactors_eq {a b d : ℕ}
    (ha : a ≠ 0) (hFactors : a.primeFactors = b.primeFactors)
    (hd : Nat.gcd a b = d)
    (hcoprime : ∃ q, a = d * q ∧ Nat.gcd q d = 1) : a = d := by
  obtain ⟨q, hq, hcop⟩ := hcoprime
  have hqOne : q = 1 := by
    by_contra hqOne
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hqOne
    have hpa : p ∣ a := hq ▸ dvd_mul_of_dvd_right hpq d
    have hpmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩
    have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors (hFactors ▸ hpmem)
    have hpd : p ∣ d := hd ▸ Nat.dvd_gcd hpa hpb
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpq hpd)
  simpa [hqOne] using hq

private theorem configurations_avoids_strong {F : Finset (Finset ℕ)} {k r : ℕ}
    (hfree : SunflowerFree r F) :
    NoConstantPairwiseGcdCoprimeSubsets r ((configurations F k).image value) := by
  classical
  intro G hG hcard
  rintro ⟨d, _, hgcd, hcop⟩
  let H := (configurations F k).filter fun x => value x ∈ G
  have hHConfig : H ⊆ configurations F k := Finset.filter_subset _ _
  have hValue {x : Configuration F} (hx : x ∈ H) : value x ∈ G :=
    (Finset.mem_filter.mp hx).2
  have hImage : H.image value = G := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact hValue hx
    · intro ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hG ha)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ha⟩, rfl⟩
  have hInj := value_injOn F k |>.mono hHConfig
  have hHcard : H.card = r := by
    rw [← Finset.card_image_of_injOn hInj, hImage, hcard]
  let support (x : Configuration F) : Finset ℕ := x.1.val
  have hSupportInj : Set.InjOn support (H : Set (Configuration F)) := by
    intro x hx y hy hSame
    by_contra hne
    have hSameFactors : (value x).primeFactors = (value y).primeFactors := by
      change (encode x.1.val x.2).primeFactors = (encode y.1.val y.2).primeFactors
      rw [encode_primeFactors (mem_configurations (hHConfig hx)).1,
        encode_primeFactors (mem_configurations (hHConfig hy)).1]
      exact congrArg (Finset.image primeLabel) hSame
    have hDiff : value x ≠ value y := fun h => hne (hInj hx hy h)
    have hab := hgcd (hValue hx) (hValue hy) hDiff
    have hba := hgcd (hValue hy) (hValue hx) hDiff.symm
    have hxEq := eq_common_of_primeFactors_eq (encode_pos _ _).ne' hSameFactors hab
      (hcop _ (hValue hx))
    have hyEq := eq_common_of_primeFactors_eq (encode_pos _ _).ne' hSameFactors.symm hba
      (hcop _ (hValue hy))
    exact hDiff (hxEq.trans hyEq.symm)
  let B := H.image support
  have hBF : B ⊆ F := by
    intro S hS
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
    exact x.1.property
  have hBcard : B.card = r := (Finset.card_image_of_injOn hSupportInj).trans hHcard
  apply hfree B hBF hBcard
  refine ⟨(F.biUnion id).filter fun p => primeLabel p ∣ d, ?_⟩
  intro S hS T hT hST
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hT
  have hxy : x ≠ y := fun h => hST (congrArg support h)
  have hd := hgcd (hValue hx) (hValue hy) (fun h => hxy (hInj hx hy h))
  ext p
  have hp : p ∈ support x ∩ support y ↔ primeLabel p ∣ d := by
    rw [Finset.mem_inter, ← primeLabel_dvd_value (hHConfig hx),
      ← primeLabel_dvd_value (hHConfig hy), ← Nat.dvd_gcd_iff, hd]
  rw [Finset.mem_filter, hp]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  have hpx : p ∈ support x := (Finset.mem_inter.mp (hp.mpr h)).1
  exact Finset.mem_biUnion.mpr ⟨support x, x.1.property, hpx⟩

/-- Allow every positive exponent assignment on each support of a uniform sunflower-free family. -/
theorem exists_strong_family_of_uniform {r k m : ℕ} {F : Finset (Finset ℕ)}
    (hm : 0 < m) (hmk : m ≤ k) (hF : Uniform m F) (hfree : SunflowerFree r F) :
    ∃ A : Finset ℕ, AllBigOmega k A ∧ NoConstantPairwiseGcdCoprimeSubsets r A ∧
      A.card = F.card * (k - 1).choose (m - 1) := by
  classical
  refine ⟨(configurations F k).image value, ?_, configurations_avoids_strong hfree, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨encode_pos _ _, (cardFactors_encode _ _).trans (mem_configurations hx).2⟩
  · rw [Finset.card_image_of_injOn (value_injOn F k), configurations, Finset.card_sigma]
    have hcount (S : ↥F) : (positiveAssignments k S.val).card = (k - 1).choose (m - 1) := by
      have hS : Fintype.card S.val = m := (Fintype.card_coe _).trans (hF _ S.property)
      rw [card_positiveAssignments (hS ▸ hm) (hS ▸ hmk), hS]
    simp [hcount]

end Erdos535
