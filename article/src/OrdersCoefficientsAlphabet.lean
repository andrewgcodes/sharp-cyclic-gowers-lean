import OrdersCoefficientsBoxes

/-! A uniform finite alphabet for all intermediate evaluations. Each
extension uses two positive entries and one negative entry at that point. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {X V : Type} [AddCommGroup V]
variable {j k r d b : ℕ}

def alphabet (P : Finset V) : ℕ → Finset V
  | 0 => P
  | k+1 => ((alphabet P k) ×ˢ (alphabet P k) ×ˢ (alphabet P k)).image
      (fun z => z.1 - z.2.1 + z.2.2)

lemma alphabet_step {A : Finset V} {x y z : V}
    (hx : x ∈ alphabet A k) (hy : y ∈ alphabet A k) (hz : z ∈ alphabet A k) :
    x-y+z ∈ alphabet A (k+1) :=
  mem_image.mpr ⟨(x,y,z),mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩,rfl⟩

lemma alphabet_card (A : Finset V) (k : ℕ) : (alphabet A k).card ≤ A.card^(3^k) := by
  induction k with
  | zero => simp [alphabet]
  | succ k ih =>
    rw [alphabet,pow_succ,pow_mul]
    apply card_image_le.trans
    rw [card_product,card_product,show 3 = 2+1 from rfl,pow_succ,sq,mul_assoc]
    exact Nat.mul_le_mul ih (Nat.mul_le_mul ih ih)

lemma ibox_neg {U : Fin d → V} {x : V} (h : IBox b U x) : IBox b U (-x) := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨-z,fun i => by simpa using hz i,by simp [ev]⟩

lemma triple {U W Y : Fin d → V} {x y z : V}
    (hx : IBox b U x) (hy : IBox b W y) (hz : IBox b Y z) :
    IBox b (Fin.append (Fin.append U W) Y) (x-y+z) := by
  rw [sub_eq_add_neg]
  exact (hx.append (ibox_neg hy)).append hz

omit [AddCommGroup V] in
lemma append_mem {U : Fin r → V} {W : Fin d → V} {A : Finset V}
    (hu : ∀ i, U i ∈ A) (hw : ∀ i, W i ∈ A) : ∀ i, Fin.append U W i ∈ A := by
  intro i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hu i
  | right i => rw [Fin.append_right]; exact hw i

lemma alphabet_signed {A : Finset V} {x : V} (h : x ∈ alphabet A k) :
    ∃ W : Fin (3^k) → V, (∀ i, W i ∈ A) ∧ IBox 0 W x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero]
    exact ⟨_,fun _ => h,IBox.one x 0⟩
  | succ k ih =>
    obtain ⟨⟨u,v,w⟩,hu,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_product.mp hu
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₂
    obtain ⟨U,hU,hx⟩ := ih h₁
    obtain ⟨W,hW,hy⟩ := ih h₂
    obtain ⟨Y,hY,hz⟩ := ih h₃
    rw [show 3^(k+1) = 3^k+3^k+3^k by ring]
    exact ⟨_,append_mem (append_mem hU hW) hY,triple hx hy hz⟩

lemma alphabet_provenance {S : X → Prop} {f : X → V} {A : Finset V} {P : Fin d → V}
    (ha : ∀ x ∈ A, ∃ y, S y ∧ f y = x)
    {Y : Fin r → V} (h : ∀ i, Y i ∈ alphabet A k ∨ ∃ j, P j = Y i) :
    ∃ W : Fin r → Fin (3^k) → V, (∀ i j, source S f P (W i j)) ∧
      ∀ i, IBox 0 (W i) (Y i) := by
  have hs (i) : ∃ W : Fin (3^k) → V, (∀ j, source S f P (W j)) ∧ IBox 0 W (Y i) := by
    rcases h i with hi|hi
    · obtain ⟨W,hW,he⟩ := alphabet_signed hi
      exact ⟨W,fun j => Or.inl (ha _ (hW j)),he⟩
    · exact ⟨fun _ => Y i,fun _ => Or.inr hi,singleton_signed _ (by positivity)⟩
  choose W hw he using hs
  exact ⟨W,hw,he⟩

#print axioms alphabet_provenance
end Cyclic.Orders.Coefficients
end
