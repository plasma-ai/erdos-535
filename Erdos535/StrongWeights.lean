module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Finite weights for choosing one exponent per prime -/

@[expose] public section

open scoped ArithmeticFunction.Omega BigOperators Classical

namespace Erdos535

noncomputable section

/-- The weight at zero collects the tail of the geometric distribution. -/
def exponentWeight (b : ℝ) (k : ℕ) (j : Fin (k + 1)) : ℝ :=
  if j.val = 0 then ((1 + b) ^ k)⁻¹ else b / (1 + b) ^ j.val

/-- Each exponent has a nonnegative weight for a positive base parameter. -/
theorem exponentWeight_nonneg {b : ℝ} (hb : 0 < b) (k : ℕ) (j : Fin (k + 1)) :
    0 ≤ exponentWeight b k j := by
  unfold exponentWeight
  split <;> positivity

/-- The geometric weights, including the tail at zero, sum to one. -/
theorem sum_exponentWeight {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∑ j : Fin (k + 1), exponentWeight b k j = 1 := by
  have hbase : 1 + b ≠ 0 := (add_pos zero_lt_one hb).ne'
  have hstep (j : ℕ) : b / (1 + b) ^ (j + 1) = ((1 + b) ^ j)⁻¹ - ((1 + b) ^ (j + 1))⁻¹ := by
    rw [pow_succ]
    field_simp [hbase, pow_ne_zero j hbase]
    ring
  rw [Fin.sum_univ_succ]
  simp only [exponentWeight, Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero,
    ite_false, hstep]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((1 + b) ^ j)⁻¹ - ((1 + b) ^ (j + 1))⁻¹),
    Finset.sum_range_sub']
  simp

/-- At every prime dividing `a`, the choice has the exponent of `a`. -/
def MatchesExponents {P : Finset ℕ} {k : ℕ} (f : P → Fin (k + 1)) (a : ℕ) : Prop :=
  ∀ p : P, p.val ∈ a.primeFactors → (f p).val = a.factorization p.val

/-- Weight a complete choice by multiplying the weights of its exponents. -/
def choiceWeight {P : Finset ℕ} {k : ℕ} (b : ℝ) (f : P → Fin (k + 1)) : ℝ :=
  ∏ p : P, exponentWeight b k (f p)

/-- Multiplying the nonnegative exponent weights gives a nonnegative choice weight. -/
theorem choiceWeight_nonneg {P : Finset ℕ} {k : ℕ} {b : ℝ} (hb : 0 < b)
    (f : P → Fin (k + 1)) : 0 ≤ choiceWeight b f :=
  Finset.prod_nonneg fun p _ => exponentWeight_nonneg hb k (f p)

/-- The product weights sum to one over all exponent choices. -/
theorem sum_choiceWeight {P : Finset ℕ} {k : ℕ} {b : ℝ} (hb : 0 < b) :
    ∑ f : P → Fin (k + 1), choiceWeight b f = 1 := by
  unfold choiceWeight
  rw [← Fintype.prod_sum (fun (_ : P) j => exponentWeight b k j)]
  simp only [sum_exponentWeight hb k, Finset.prod_const_one]

/-- The weight of matching `a` is the product over its distinct prime factors. -/
theorem sum_choiceWeight_matching {P : Finset ℕ} {k a : ℕ} {b : ℝ} (hb : 0 < b)
    (ha : a.primeFactors ⊆ P) (hk : Ω a = k) :
    (∑ f : P → Fin (k + 1), if MatchesExponents f a then choiceWeight b f else 0) =
      b ^ a.primeFactors.card / (1 + b) ^ k := by
  classical
  let permitted (p : P) (j : Fin (k + 1)) : Prop :=
    p.val ∈ a.primeFactors → j.val = a.factorization p.val
  let mask (p : P) (j : Fin (k + 1)) : ℝ :=
    if permitted p j then exponentWeight b k j else 0
  have hsum : ∑ p ∈ a.primeFactors, a.factorization p = k := by
    simpa only [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization] using hk
  have hmask (f : P → Fin (k + 1)) :
      (if MatchesExponents f a then choiceWeight b f else 0) = ∏ p : P, mask p (f p) := by
    by_cases h : MatchesExponents f a
    · rw [ite_eq_left h, choiceWeight]
      refine Finset.prod_congr rfl ?_
      intro p _
      exact (show mask p (f p) = exponentWeight b k (f p) from ite_eq_left (h p)).symm
    · rw [ite_eq_right h]
      have hf : ¬ ∀ p, permitted p (f p) := h
      obtain ⟨p, hp⟩ := not_forall.mp hf
      exact (Finset.prod_eq_zero (Finset.mem_univ p)
        (show mask p (f p) = 0 from ite_eq_right hp)).symm
  have hlocal (p : P) :
      ∑ j : Fin (k + 1), mask p j =
        if p.val ∈ a.primeFactors then b / (1 + b) ^ a.factorization p.val else 1 := by
    by_cases hp : p.val ∈ a.primeFactors
    · have hle : a.factorization p.val ≤ k := by
        rw [← hsum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
      have hne : a.factorization p.val ≠ 0 := by
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
      let j₀ : Fin (k + 1) := ⟨a.factorization p.val, Nat.lt_succ_of_le hle⟩
      rw [ite_eq_left hp, Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
      · simp [mask, permitted, j₀, exponentWeight, hne]
      · intro j _ hj
        have hj' : j.val ≠ a.factorization p.val := fun h => hj (Fin.ext h)
        have hm : ¬ permitted p j := fun h => hj' (h hp)
        exact ite_eq_right hm
    · rw [ite_eq_right hp]
      calc
        ∑ j : Fin (k + 1), mask p j = ∑ j : Fin (k + 1), exponentWeight b k j := by
          apply Finset.sum_congr rfl
          intro j _
          exact ite_eq_left (show permitted p j from fun h => (hp h).elim)
        _ = 1 := sum_exponentWeight hb k
  calc
    (∑ f : P → Fin (k + 1), if MatchesExponents f a then choiceWeight b f else 0) =
        ∑ f : P → Fin (k + 1), ∏ p : P, mask p (f p) := by
      exact Finset.sum_congr rfl (fun f _ => hmask f)
    _ = ∏ p : P, ∑ j : Fin (k + 1), mask p j := (Fintype.prod_sum mask).symm
    _ = ∏ p : P, if p.val ∈ a.primeFactors then b / (1 + b) ^ a.factorization p.val else 1 := by
      exact Finset.prod_congr rfl (fun p _ => hlocal p)
    _ = ∏ p ∈ a.primeFactors, b / (1 + b) ^ a.factorization p := by
      rw [Finset.prod_coe_sort (s := P) (f := fun p : ℕ =>
        if p ∈ a.primeFactors then b / (1 + b) ^ a.factorization p else 1), ← Finset.prod_filter]
      congr 1
      ext p
      exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨ha h, h⟩⟩
    _ = b ^ a.primeFactors.card / (1 + b) ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, hsum]

end

end Erdos535
