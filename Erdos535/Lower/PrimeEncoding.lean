module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-! # Encoding finite sets by products of distinct primes -/

@[expose] public section

namespace Erdos535

variable {α : Type*} {p : α → ℕ}

/-- The squarefree integer associated to a set with distinct prime labels. -/
def primeProduct (p : α → ℕ) (s : Finset α) : ℕ := s.prod p

/-- Encode a finite assignment of exponents at distinct prime labels. -/
def primePowerProduct (p : α → ℕ) (s : Finset α) (e : α → ℕ) : ℕ :=
  s.prod fun x => p x ^ e x

/-- A product of prime labels is positive. -/
theorem primeProduct_pos (hp : ∀ x, (p x).Prime) (s : Finset α) :
    0 < primeProduct p s :=
  Finset.prod_pos fun x _ => (hp x).pos

/-- A product of powers of prime labels is positive. -/
theorem primePowerProduct_pos (hp : ∀ x, (p x).Prime) (s : Finset α) (e : α → ℕ) :
    0 < primePowerProduct p s e :=
  Finset.prod_pos fun x _ => pow_pos (hp x).pos _

/-- A uniform upper bound on each label gives a power bound for their product. -/
theorem primeProduct_le_pow (s : Finset α) {P : ℕ} (hP : ∀ x ∈ s, p x ≤ P) :
    primeProduct p s ≤ P ^ s.card := by
  simpa [primeProduct] using
    (Finset.prod_le_prod hP : s.prod p ≤ ∏ _x ∈ s, P)

/-- A family of `m`-element sets with prime labels at most `P` encodes into `[1, P ^ m]`. -/
theorem image_primeProduct_subset_Icc (hp : ∀ x, (p x).Prime) {P m : ℕ}
    (hP : ∀ x, p x ≤ P) {F : Finset (Finset α)}
    (hF : ∀ A ∈ F, A.card = m) : F.image (primeProduct p) ⊆ Finset.Icc 1 (P ^ m) := by
  intro n hn
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_Icc.mpr ⟨primeProduct_pos hp A,
    hF A hA ▸ primeProduct_le_pow A (fun x _ => hP x)⟩

/-- Prime powers in the encoding contribute only at labels in the range of `p`. -/
theorem primePowerProduct_factorization_outside (hp : ∀ x, (p x).Prime)
    (s : Finset α) (e : α → ℕ) {q : ℕ} (hq : q ∉ Set.range p) :
    (primePowerProduct p s e).factorization q = 0 := by
  rw [primePowerProduct, Nat.factorization_prod_apply fun a _ => pow_ne_zero _ (hp a).ne_zero]
  apply Finset.sum_eq_zero
  intro a _
  rw [(hp a).factorization_pow, Finsupp.single_apply, ite_eq_right (fun heq => hq ⟨a, heq⟩)]

private theorem primeProduct_factorization_outside (hp : ∀ x, (p x).Prime)
    (s : Finset α) {q : ℕ} (hq : q ∉ Set.range p) :
    (primeProduct p s).factorization q = 0 := by
  simpa [primePowerProduct, primeProduct] using
    primePowerProduct_factorization_outside hp s (fun _ => 1) hq

variable [DecidableEq α]

/-- Distinct prime labels let the factorization recover the assigned exponent at each label. -/
theorem primePowerProduct_factorization_at (hi : Function.Injective p)
    (hp : ∀ x, (p x).Prime) (s : Finset α) (e : α → ℕ) (x : α) :
    (primePowerProduct p s e).factorization (p x) = if x ∈ s then e x else 0 := by
  rw [primePowerProduct, Nat.factorization_prod_apply fun a _ => pow_ne_zero _ (hp a).ne_zero]
  have hzero (a : α) (hne : a ≠ x) : ((p a) ^ e a).factorization (p x) = 0 := by
    rw [(hp a).factorization_pow, Finsupp.single_apply, ite_eq_right (fun heq => hne (hi heq))]
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, Finset.sum_eq_single_of_mem x hx fun a _ hne => hzero a hne]
    rw [(hp x).factorization_pow, Finsupp.single_eq_same]
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun a ha => hzero a (fun heq => hx (heq ▸ ha))

private theorem primeProduct_factorization_at (hi : Function.Injective p)
    (hp : ∀ x, (p x).Prime) (s : Finset α) (x : α) :
    (primeProduct p s).factorization (p x) = if x ∈ s then 1 else 0 := by
  simpa [primePowerProduct, primeProduct] using
    primePowerProduct_factorization_at hi hp s (fun _ => 1) x

/-- The product of distinct prime labels determines the original set. -/
theorem primeProduct_injective (hi : Function.Injective p)
    (hp : ∀ x, (p x).Prime) : Function.Injective (primeProduct p) := by
  intro s t h
  ext x
  have h' := congrArg (fun n : ℕ => n.factorization (p x)) h
  simp only [primeProduct_factorization_at hi hp] at h'
  by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all

/-- The gcd of two squarefree encodings encodes the intersection of the sets. -/
theorem gcd_primeProduct (hi : Function.Injective p)
    (hp : ∀ x, (p x).Prime) (s t : Finset α) :
    Nat.gcd (primeProduct p s) (primeProduct p t) = primeProduct p (s ∩ t) := by
  have hs := (primeProduct_pos hp s).ne'
  have ht := (primeProduct_pos hp t).ne'
  refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hs)
    (primeProduct_pos hp (s ∩ t)).ne' fun q => ?_
  rw [Nat.factorization_gcd hs ht]
  change min ((primeProduct p s).factorization q) ((primeProduct p t).factorization q) = _
  by_cases hq : q ∈ Set.range p
  · obtain ⟨x, rfl⟩ := hq
    rw [primeProduct_factorization_at hi hp, primeProduct_factorization_at hi hp,
      primeProduct_factorization_at hi hp]
    by_cases hs' : x ∈ s <;> by_cases ht' : x ∈ t <;> simp [hs', ht']
  · simp [primeProduct_factorization_outside hp _ hq]

/-- A sunflower-free family gives an equally large family with no constant pairwise gcd. -/
theorem image_primeProduct_noConstantPairwiseGcd (hi : Function.Injective p)
    (hp : ∀ x, (p x).Prime) {F : Finset (Finset α)} {r : ℕ}
    (hF : ∀ G ⊆ F, G.card = r → ¬ ∃ K : Finset α,
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) :
    ∀ G ⊆ F.image (primeProduct p), G.card = r →
      ¬ ∃ d, (G : Set ℕ).Pairwise fun a b => Nat.gcd a b = d := by
  intro G hG hcard
  rintro ⟨d, hd⟩
  let H := F.filter fun A => primeProduct p A ∈ G
  have hmem {A : Finset α} (hA : A ∈ H) : primeProduct p A ∈ G :=
    (Finset.mem_filter.mp hA).2
  have himage : H.image (primeProduct p) = G := by
    ext n
    constructor
    · rintro hn
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hn
      exact hmem hA
    · intro hn
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (hG hn)
      exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hn⟩, rfl⟩
  have hH : H ⊆ F := Finset.filter_subset _ _
  have hHcard : H.card = r := by
    rw [← hcard, ← himage, Finset.card_image_of_injective _ (primeProduct_injective hi hp)]
  have hgcd {A B : Finset α} (hA : A ∈ H) (hB : B ∈ H) (hne : A ≠ B) :
      primeProduct p (A ∩ B) = d := by
    rw [← gcd_primeProduct hi hp A B]
    exact hd (hmem hA) (hmem hB) (fun heq => hne (primeProduct_injective hi hp heq))
  apply hF H hH hHcard
  by_cases hex : ∃ A ∈ H, ∃ B ∈ H, A ≠ B
  · obtain ⟨A, hA, B, hB, hne⟩ := hex
    exact ⟨A ∩ B, fun C hC D hD hCD =>
      primeProduct_injective hi hp ((hgcd hC hD hCD).trans (hgcd hA hB hne).symm)⟩
  · exact ⟨∅, fun A hA B hB hne => (hex ⟨A, hA, B, hB, hne⟩).elim⟩

end Erdos535
