module

public import Mathlib.Data.Finset.Preimage

/-! # Padding a family of finite sets to uniform size -/

@[expose] public section

open scoped Classical

namespace Erdos535

universe u

private def leftTag {α : Type u} : α ↪ α ⊕ (Finset α × ℕ) :=
  ⟨Sum.inl, Sum.inl_injective⟩

private def rightTag {α : Type u} (A : Finset α) : ℕ ↪ α ⊕ (Finset α × ℕ) :=
  ⟨fun i => Sum.inr (A, i), fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

private theorem padding_disjoint {α : Type u} (A : Finset α) (n : ℕ) :
    Disjoint (A.map leftTag) ((Finset.range n).map (rightTag A)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hy
  simp [leftTag, rightTag] at hi

private def pad {α : Type u} (k : ℕ) (A : Finset α) :
    Finset (α ⊕ (Finset α × ℕ)) :=
  (A.map leftTag).disjUnion ((Finset.range (k - A.card)).map (rightTag A))
    (padding_disjoint A (k - A.card))

private theorem mem_pad_left {α : Type u} (k : ℕ) (A : Finset α) (x : α) :
    Sum.inl x ∈ pad k A ↔ x ∈ A := by
  simp [pad, Finset.mem_map, leftTag, rightTag]

private theorem pad_injective {α : Type u} (k : ℕ) :
    Function.Injective (pad (α := α) k) := by
  intro A B h
  ext x
  rw [← mem_pad_left k A x, ← mem_pad_left k B x, h]

private theorem card_pad {α : Type u} {k : ℕ} {A : Finset α} (h : A.card ≤ k) :
    (pad k A).card = k := by
  rw [pad, Finset.card_disjUnion, Finset.card_map, Finset.card_map, Finset.card_range]
  exact Nat.add_sub_of_le h

/-- Pad each set to size `k` with elements tagged by the set itself.
A sunflower in the padded family restricts to one in the original family. -/
theorem exists_uniform_family_card_eq {r k : ℕ} {α : Type u} [DecidableEq α]
    (F : Finset (Finset α)) (hc : ∀ A ∈ F, A.card ≤ k) :
    ∃ P : Finset (Finset (α ⊕ (Finset α × ℕ))),
      P.card = F.card ∧ (∀ A ∈ P, A.card = k) ∧
      ∀ H ⊆ P, H.card = r →
        (∃ K : Finset (α ⊕ (Finset α × ℕ)),
          ∀ A ∈ H, ∀ B ∈ H, A ≠ B → ∀ x, (x ∈ A ∧ x ∈ B) ↔ x ∈ K) →
        ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
          ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  let embedding : Finset α ↪ Finset (α ⊕ (Finset α × ℕ)) :=
    ⟨pad k, pad_injective k⟩
  refine ⟨F.map embedding, by simp, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hA
    exact card_pad (hc B hB)
  rintro H hH hcard ⟨K, hK⟩
  obtain ⟨G, hGF, rfl⟩ := Finset.subset_map_iff.mp hH
  refine ⟨G, hGF, by simpa using hcard, K.preimage Sum.inl Sum.inl_injective.injOn, ?_⟩
  intro A hA B hB hne
  ext x
  simpa only [embedding, Function.Embedding.coeFn_mk, Finset.mem_inter, mem_pad_left,
    Finset.mem_preimage] using
    hK (embedding A) (Finset.mem_map_of_mem _ hA) (embedding B)
      (Finset.mem_map_of_mem _ hB) (fun h => hne (embedding.injective h)) (Sum.inl x)

/-- A sunflower threshold for uniform sets also applies to sets of cardinality at most `k`. -/
theorem exists_sunflower_of_card_le_of_threshold {r k Q : ℕ} {α : Type u} [DecidableEq α]
    (uniform : ∀ (β : Type u) (F : Finset (Finset β)),
      (∀ A ∈ F, A.card = k) → Q < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset β,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K)
    (F : Finset (Finset α)) (hc : ∀ A ∈ F, A.card ≤ k) (hF : Q < F.card) :
    ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  obtain ⟨P, hcard, hP, hrestrict⟩ := exists_uniform_family_card_eq (r := r) F hc
  obtain ⟨H, hH, hHcard, K, hK⟩ := uniform _ P hP (by simpa only [hcard] using hF)
  refine hrestrict H hH hHcard ⟨K, ?_⟩
  intro A hA B hB hne x
  simpa only [Finset.mem_inter] using
    Iff.of_eq (congrArg (fun S => x ∈ S) (hK A hA B hB hne))

/-- Apply the uniform exponential bound to a family whose sets have size at most `k`. -/
theorem exists_sunflower_of_card_le {r C k : ℕ} {α : Type u} [DecidableEq α]
    (uniform : ∀ (j : ℕ) (β : Type u) (F : Finset (Finset β)),
      (∀ A ∈ F, A.card = j) → C ^ j < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset β,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K)
    (F : Finset (Finset α)) (hc : ∀ A ∈ F, A.card ≤ k) (hF : C ^ k < F.card) :
    ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K :=
  exists_sunflower_of_card_le_of_threshold (uniform k) F hc hF

end Erdos535
