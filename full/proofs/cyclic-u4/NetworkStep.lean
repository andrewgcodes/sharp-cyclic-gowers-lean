import NetworkBox
import NetworkGreedy
import NetworkHits

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

variable {M : ℕ} {A : Finset V} {R : Rel H d} {U : H → Fin d → V} {P : Fin k → V}
variable {B C K : Finset H}

def Layer (U : H → Fin d → V) (P : Fin k → V) (R : Rel H d) (t : H)
    (B : Finset H) (M : ℕ) :=
  ∃ D : ℕ, 0 < D ∧ D ≤ M ∧
    ∀ b ∈ B, ∀ c ∈ occ R (t + b), Word M P (D • ev (U (t+b)) c)

def growth (n : ℕ) := (2^(n^5))^(width n) * (n * (2^(n^5) * (1 + 2^n)))
def cost (n m : ℕ) := growth n ^ m * 2 ^ n

omit [Fintype H] in
lemma occ_valid (h : Valid (2^n) U A R) {z : H} {c : Vec d} (hc : c ∈ occ R z) :
    Small (2^n) c ∧ ev (U z) c ∈ A := by
  obtain ⟨_,hb⟩ := hc
  exact ⟨(batch_valid h hb).1,(batch_valid h hb).2.1⟩

omit [Fintype H] in
lemma layer_zero (h : Valid (2^n) U A R) (hk : Keeps n U P B) :
    Layer U P R 0 B (cost n 0) := by
  simp only [cost,pow_zero,one_mul]
  refine ⟨1,by decide,one_le_pow₀ (by decide),?_⟩
  intro b hb c hc
  rw [zero_add] at hc
  rw [zero_add,one_smul]
  exact hk b hb c (occ_valid h hc).1

def edges (r : H) (B C : Finset H) : Finset H :=
  let e := (B ×ˢ C).image (fun p => r + p.1 - p.2)
  e ∪ e.image Neg.neg

omit [Fintype H] in
lemma edges_card (r : H) (B C : Finset H) :
    (edges r B C).card ≤ 2 * (B.card * C.card) := by
  let e := (B ×ˢ C).image (fun p => r + p.1 - p.2)
  have he : e.card ≤ B.card * C.card := card_image_le.trans_eq (card_product _ _)
  rw [two_mul]
  exact (card_union_le _ _).trans (add_le_add he (card_image_le.trans he))

omit [Fintype H] in
lemma edges_mem {s t r b b' y : H} (e : s = t + r) (hb : b ∈ B) (hb' : b' ∈ C)
    (hy : y = (s+b) - (t+b') ∨ y = (t+b') - (s+b)) :
    y ∈ edges r B C := by
  let f := fun p : H × H => r + p.1 - p.2
  have h : r + b - b' ∈ (B ×ˢ C).image f := mem_image.mpr ⟨(b,b'),mem_product.mpr ⟨hb,hb'⟩,rfl⟩
  subst s
  rcases hy with rfl|rfl
  · apply mem_union_left
    rw [show t+r+b-(t+b') = r+b-b' by abel]
    exact h
  · apply mem_union_right
    rw [show t+b'-(t+r+b) = -(r+b-b') by abel]
    exact mem_image_of_mem Neg.neg h

omit [Fintype H] in
lemma step_word (h : Valid (2^n) U A R) {s t r b : H} (e : s = t + r)
    (hb : b ∈ B) (hk : Keeps n U P (edges r B C)) {D : ℕ} (hd : D ≤ M)
    (hc : ∀ b' ∈ C, ∀ c ∈ occ R (t + b'), Word M P (D • ev (U (t+b')) c)) :
    ∀ c ∈ tests R (s+b,t) C, Word (M+M*2^n) P (D • ev (U (s+b)) c) := by
  rintro c ⟨b',hb',hr⟩
  obtain ⟨_,_,u,v,y,hu,hv,hy,he⟩ := batch_valid h hr
  have hw := hk y (edges_mem e hb hb' hy) v hv
  have hp := hc b' hb' u hu
  rw [he,smul_neg,smul_add]
  exact (hp.add (hw.scale hd)).neg

omit [Fintype H] in
lemma step_vertex (h : Valid (2^n) U A R) (hn : 2 ≤ n) (hd : d ≤ n)
    {s t r b : H} (e : s = t + r)
    (hb : b ∈ B) (hk : Keeps n U P (edges r B C)) {D : ℕ} (hD : D ≤ M)
    (hc : ∀ b' ∈ C, ∀ c ∈ occ R (t + b'), Word M P (D • ev (U (t+b')) c))
    (hs : Complete R (s+b,t) C) :
    ∃ l : ℕ, 0 < l ∧ l ≤ 2^(n^5) ∧ ∀ c ∈ occ R (s+b),
      Word (n * (2^(n^5) * (M+M*2^n))) P ((l*D) • ev (U (s+b)) c) := by
  have ht : ∀ c ∈ tests R (s+b,t) C, Small (2^n) c := by
    rintro c ⟨_,_,hh⟩
    exact (batch_valid h hh).1
  obtain ⟨l,hl,hl',he⟩ := extend hn hd (U (s+b)) P _ ht (step_word h e hb hk hD hc)
  exact ⟨l,hl,hl',fun c hocc => he c (occ_valid h hocc).1 (hs (mem_hull hocc))⟩

lemma prod_bound {X : Type} (S : Finset X) {m L : ℕ} (f : X → ℕ) (hl : 0 < L)
    (hf : ∀ x, f x ≤ L) (hs : S.card ≤ m) : ∏ x ∈ S, f x ≤ L ^ m := by
  calc
    _ ≤ ∏ _ ∈ S, L := prod_le_prod' fun x _ => hf x
    _ = _ := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hl hs

omit [Fintype H] in
/-- All children of the same subset sum use one parent layer. Only one minor per
offset is needed to clear all denominators, independently of branching. -/
theorem step (h : Valid (2^n) U A R) (hn : 2 ≤ n) (hd : d ≤ n)
    {s t r : H} (e : s = t + r) (hB : B.card ≤ width n)
    (hk : Keeps n U P (edges r B C))
    (hs : ∀ b ∈ B, Complete R (s+b,t) C)
    (hc : Layer U P R t C M) : Layer U P R s B (growth n * M) := by
  obtain ⟨D,hD,hD',hc⟩ := hc
  have h₁ (b : ↥B) := step_vertex h hn hd e b.property hk hD' hc (hs b b.property)
  choose l hl hl' hrep using h₁
  have h₂ : (univ : Finset ↥B).card ≤ width n := by
    rw [card_univ,Fintype.card_coe]; exact hB
  have hp : 0 < 2^(n^5) := by positivity
  have h₃ := prod_bound univ l hp hl' h₂
  refine ⟨(∏ b, l b) * D,Nat.mul_pos (prod_pos (fun b _ => hl b)) hD,?_,?_⟩
  · rw [growth,mul_assoc]
    apply Nat.mul_le_mul h₃
    exact hD'.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega)
      (Nat.mul_pos hp (by positivity))))
  · intro b hb c hocc
    let b' : ↥B := ⟨b,hb⟩
    have h₄ := prod_bound (univ.erase b') l hp hl' ((card_le_card (erase_subset _ _)).trans h₂)
    have hw := (hrep b' c hocc).scale h₄
    rw [← mul_smul,← mul_assoc _ (l b') D, mul_comm _ (l b'),mul_prod_erase _ _ (mem_univ b')] at hw
    apply hw.mono
    unfold growth
    exact le_of_eq (by ring)

#print axioms step

end Cyclic.Network
end
