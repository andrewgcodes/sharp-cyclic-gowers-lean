import Network

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects)
namespace Common
variable {A : Finset V} {e m : ℕ} {K : ℝ}

def radius (n : ℕ) := 2^(n^2)
def minor (n : ℕ) := 2^(n^10)

def atoms (A : Finset V) (n : ℕ) :=
  ((Icc (-(minor n : ℤ)) (minor n : ℤ)) ×ˢ (A-A)).image (fun p => p.1 • p.2)
def alphabet (A : Finset V) (n : ℕ) := Cube.vocab (atoms A n) (n+1)
def columns [Module ℚ V] (A : Finset V) (n : ℕ) :=
  (range (minor n + 1) ×ˢ alphabet A n).image (fun p => (p.1:ℚ)⁻¹ • p.2)

lemma atom_mem {z : ℤ} (hz : z.natAbs ≤ minor n) {x : V} (hx : x ∈ A-A) :
    z • x ∈ atoms A n := by
  refine mem_image.mpr ⟨(z,x),mem_product.mpr ⟨mem_Icc.mpr ?_,hx⟩,rfl⟩
  constructor <;> omega

lemma sum_vocab {X : Type} (f : X → V) (S : Finset V) (I : Finset X)
    (h : ∀ i ∈ I, f i ∈ S) : (∑ i ∈ I, f i) ∈ Cube.vocab S I.card := by
  induction I using Finset.induction_on with
  | empty => simpa using Cube.vocab_zero S 0
  | @insert i I hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_comm (f i)]
    exact Cube.voc_add (ih (fun j hj => h j (mem_insert_of_mem hj)))
      (Cube.vocab_mem (h i (mem_insert_self _ _)))

lemma comb_mem (hd : d ≤ n) (c : Vec d) (hc : Small (minor n) c)
    (y : Fin d → V) (hy : ∀ i, y i ∈ A-A) :
    (∑ i, c i • y i) ∈ Cube.vocab (atoms A n) n := by
  have h := sum_vocab (fun i => c i • y i) (atoms A n) univ
    (fun i _ => atom_mem (hc i) (hy i))
  rw [card_univ,Fintype.card_fin] at h
  exact Cube.voc_le hd h

lemma col_mem [Module ℚ V] {D : ℕ} (hD : D ≤ minor n)
    {v : V} (hv : v ∈ Cube.vocab (atoms A n) n) :
    (D:ℚ)⁻¹ • v ∈ columns A n := by
  exact mem_image.mpr ⟨(D,v),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hD),
    Cube.voc_le (Nat.le_succ _) hv⟩,rfl⟩

lemma radius_bound (hn : 2 ≤ n) : 2^n + 2^n ≤ radius n := by
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma minor_bound (hn : 2 ≤ n) (he : e ≤ n) : Short.bound e (radius n) ≤ minor n := by
  have he' := he.trans (Nat.le_self_pow (show 2 ≠ 0 by decide) n)
  have hp : 2 ≤ n^2 := hn.trans (Nat.le_self_pow (by decide) n)
  exact (Short.bound_le hp he' (le_refl _)).trans_eq (by rw [← pow_mul]; rfl)

lemma bump (hn : 2 ≤ n) (m : ℕ) : n^m + 1 ≤ n^(m+1) :=
  plus_bound hn le_rfl (one_le_pow₀ (by omega))

lemma coeff_bound (hn : 2 ≤ n) :
    minor n * radius n + n * (minor n * radius n) ≤ 2^(n^16) := by
  have hp : 0 < n := by omega
  have h₀ : 1+n ≤ 2^n := by have := Nat.lt_two_pow_self (n := n); omega
  rw [← one_add_mul]
  apply (Nat.mul_le_mul_right _ h₀).trans
  unfold minor radius
  rw [← pow_add,← pow_add]
  have h₁ : n^10 + n^2 ≤ n^11 :=
    plus_bound hn le_rfl (Nat.pow_le_pow_right hp (by decide))
  exact Nat.pow_le_pow_right (by decide)
    ((plus_bound hn (Nat.le_self_pow (by decide : 11 ≠ 0) n) h₁).trans
      (Nat.pow_le_pow_right hp (by decide)))

lemma atoms_bound (ha : A.card ≤ 2^n) (hn : 2 ≤ n) : (atoms A n).card ≤ 2^(n^12) := by
  have hp : 0 < n := by omega
  have h₁ : (Icc (-(minor n:ℤ)) (minor n:ℤ)).card ≤ 2^(n^11) := by
    rw [Int.card_Icc]
    have h₀ : 0 < minor n := by unfold minor; positivity
    have h₂ : 4 * minor n ≤ 2^(n^11) := by
      change 2^2 * 2^(n^10) ≤ _
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide)
        (plus_bound hn (hn.trans (Nat.le_self_pow (by decide) n)) le_rfl)
    omega
  have h₂ : (A-A).card ≤ 2^(n^11) := by
    apply (card_sub_le.trans (Nat.mul_le_mul ha ha)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide)
      (plus_bound hn (Nat.le_self_pow (by decide) n) (Nat.le_self_pow (by decide) n))
  unfold atoms
  apply card_image_le.trans
  rw [card_product]
  apply (Nat.mul_le_mul h₁ h₂).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (plus_bound hn le_rfl le_rfl)

lemma alphabet_bound (ha : A.card ≤ 2^n) (hn : 2 ≤ n) : (alphabet A n).card ≤ 2^(n^16) := by
  have hv : (alphabet A n).card ≤ ((atoms A n).card + 1)^((n+1)+(n+1)) := by
    have h := Cube.len_vocab (atoms A n) (n+1)
    unfold Cube.len at h
    unfold alphabet
    exact_mod_cast h
  have h₁ : (atoms A n).card + 1 ≤ 2^(n^13) := by
    have ho := atoms_bound ha hn
    have h₂ : 1 ≤ (2:ℕ)^(n^12) := one_le_pow₀ (by decide)
    apply (Nat.add_le_add ho h₂).trans
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (bump hn 12)
  have h₂ : n + 1 ≤ n^2 := by simpa only [pow_one] using bump hn 1
  have h₃ : (n+1)+(n+1) ≤ n^3 := plus_bound hn h₂ h₂
  apply (hv.trans (Nat.pow_le_pow_left h₁ _)).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))

lemma columns_bound [Module ℚ V] (ha : A.card ≤ 2^n) (hn : 2 ≤ n) :
    (columns A n).card ≤ 2^(n^17) := by
  unfold columns
  apply card_image_le.trans
  rw [card_product,card_range]
  have hm : minor n + 1 ≤ 2^(n^16) := by
    have h₁ : 1 ≤ minor n := one_le_pow₀ (by decide)
    apply (Nat.add_le_add le_rfl h₁).trans
    unfold minor
    rw [← mul_two,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) ((bump hn 10).trans (Nat.pow_le_pow_right
      (by omega) (by decide)))
  apply (Nat.mul_le_mul hm (alphabet_bound ha hn)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (plus_bound hn le_rfl le_rfl)

#print axioms alphabet_bound
#print axioms columns_bound

end Common
end Cyclic.Network
end
