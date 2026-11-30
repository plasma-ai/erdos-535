module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # Prime-power layers of an integer -/

@[expose] public section

open scoped ArithmeticFunction.Omega BigOperators

namespace Erdos535

/-- A prime of multiplicity `k` contributes the layers indexed by `0, …, k - 1`. -/
def layers (n : ℕ) : Finset (ℕ × ℕ) :=
  n.primeFactors.biUnion (fun p => {p} ×ˢ Finset.range (n.factorization p))

/-- A layer index is present exactly when it is below the exponent of its prime. -/
theorem mem_layers {n p j : ℕ} : (p, j) ∈ layers n ↔ j < n.factorization p := by
  have hs : p ∈ n.primeFactors ↔ n.factorization p ≠ 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  simp only [layers, Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_range]
  constructor
  · rintro ⟨q, _, rfl, hj⟩
    exact hj
  · intro hj
    exact ⟨p, hs.mpr (Nat.ne_of_gt ((Nat.zero_le j).trans_lt hj)), rfl, hj⟩

private theorem layerBlocks_pairwise (n : ℕ) :
    Set.PairwiseDisjoint (n.primeFactors : Set ℕ)
      (fun p => {p} ×ˢ Finset.range (n.factorization p)) := by
  intro p _ q _ hpq
  refine Finset.disjoint_left.mpr ?_
  rintro ⟨r, j⟩ hrp hrq
  have hp : r = p := Finset.mem_singleton.mp (Finset.mem_product.mp hrp).1
  have hq : r = q := Finset.mem_singleton.mp (Finset.mem_product.mp hrq).1
  exact hpq (hp.symm.trans hq)

/-- The number of layers counts prime factors with multiplicity. -/
theorem card_layers (n : ℕ) : (layers n).card = Ω n := by
  rw [layers, Finset.card_biUnion (layerBlocks_pairwise n),
    ArithmeticFunction.cardFactors_eq_sum_factorization]
  simp [Finsupp.sum]

/-- Multiplying the prime labels of the layers reconstructs the positive integer. -/
theorem prod_layers {n : ℕ} (hn : n ≠ 0) : ∏ q ∈ layers n, q.1 = n := by
  calc
    ∏ q ∈ layers n, q.1 = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [layers, Finset.prod_biUnion (layerBlocks_pairwise n)]
      simp
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- A gcd takes the minimum at each prime, which intersects its layers. -/
theorem layers_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    layers (a.gcd b) = layers a ∩ layers b := by
  ext ⟨p, j⟩
  simp only [mem_layers, Finset.mem_inter, Nat.factorization_gcd ha hb, Finsupp.inf_apply,
    lt_min_iff]

/-- The layers determine a positive integer uniquely. -/
theorem eq_of_layers_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : layers a = layers b) :
    a = b := by
  rw [← prod_layers ha, h, prod_layers hb]

/-- The layers contributed by primes greater than the cutoff. -/
def layersAbove (y n : ℕ) : Finset (ℕ × ℕ) := (layers n).filter fun q => y < q.1

/-- A layer appears above the cutoff exactly when its prime exceeds `y` and its index exists. -/
theorem mem_layersAbove {y n p j : ℕ} :
    (p, j) ∈ layersAbove y n ↔ y < p ∧ j < n.factorization p := by
  simp [layersAbove, mem_layers, and_comm]

/-- The layer intersection formula for a gcd also holds after imposing a cutoff. -/
theorem layersAbove_gcd {a b y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    layersAbove y (a.gcd b) = layersAbove y a ∩ layersAbove y b := by
  ext ⟨p, j⟩
  simp only [mem_layersAbove, Finset.mem_inter, Nat.factorization_gcd ha hb, Finsupp.inf_apply,
    lt_min_iff]
  tauto

/-- Small-prime exponents and the layers above the cutoff determine a positive integer. -/
theorem layersAbove_inj {a b y : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsmall : ∀ p ≤ y, a.factorization p = b.factorization p)
    (hbig : layersAbove y a = layersAbove y b) : a = b := by
  apply eq_of_layers_eq ha hb
  ext ⟨p, j⟩
  by_cases hpy : p ≤ y
  · simp only [mem_layers, hsmall p hpy]
  · have hy : y < p := Nat.lt_of_not_ge hpy
    have h := Finset.ext_iff.mp hbig (p, j)
    simpa only [mem_layersAbove, hy, true_and, mem_layers] using h

/-- Matching small-prime exponents and matching large-prime intersections give equal gcds. -/
theorem gcd_eq_of_layersAbove_inter_eq {a b c d y : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hsmall₁ : ∀ p ≤ y, a.factorization p = c.factorization p)
    (hsmall₂ : ∀ p ≤ y, b.factorization p = d.factorization p)
    (hbig : layersAbove y a ∩ layersAbove y b = layersAbove y c ∩ layersAbove y d) :
    a.gcd b = c.gcd d := by
  apply layersAbove_inj (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left hc)
  · intro p hpy
    simp only [Nat.factorization_gcd ha hb, Nat.factorization_gcd hc hd, Finsupp.inf_apply,
      hsmall₁ p hpy, hsmall₂ p hpy]
  · simpa only [layersAbove_gcd ha hb, layersAbove_gcd hc hd] using hbig

/-- Each layer above the cutoff contributes a factor at least `y + 1` to `n`. -/
theorem pow_card_layersAbove_le {y n : ℕ} (hn : n ≠ 0) :
    (y + 1) ^ (layersAbove y n).card ≤ n := by
  rw [← Finset.prod_const]
  calc
    (∏ _q ∈ layersAbove y n, (y + 1)) ≤ ∏ q ∈ layersAbove y n, q.1 := by
      apply Finset.prod_le_prod
      rintro ⟨p, j⟩ hpj
      exact (mem_layersAbove.mp hpj).1
    _ ≤ ∏ q ∈ layers n, q.1 := by
      apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
      rintro ⟨p, j⟩ hpj _
      have hp : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact Nat.ne_of_gt (Nat.zero_le j |>.trans_lt (mem_layers.mp hpj))
      exact (Nat.prime_of_mem_primeFactors hp).pos
    _ = n := prod_layers hn

/-- A prime's multiplicity in `n` is at most the largest exponent with `2 ^ e ≤ n`. -/
theorem two_pow_factorization_le {n p : ℕ} (hn : n ≠ 0) : 2 ^ n.factorization p ≤ n := by
  by_cases hp : p.Prime
  · have hpdvd : p ^ n.factorization p ∣ n := (hp.pow_dvd_iff_le_factorization hn).2 le_rfl
    exact (Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpdvd)
  · simpa only [Nat.factorization_eq_zero_of_not_prime n hp, pow_zero] using
      Nat.one_le_iff_ne_zero.mpr hn

end Erdos535
