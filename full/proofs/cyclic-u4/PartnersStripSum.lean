import PartnersStripPrimitive

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {p j d m : ℕ} {f g : H p j → ℝ} {X Y ell : Fin d → H p j → ℚ}
  {α : Fin d → ℝ} {U : H p j → H p j → ℝ} {C : H p j → Finset ℝ}


def Zsum (X Y : Fin d → H p j → ℚ) (α : Fin d → ℝ) (u : J p j) :=
  ∑ i, Z (X i) (Y i) u • α i

def scalarError (Y : Fin d → H p j → ℚ) (α : Fin d → ℝ) (a : J p j)
    (v : (Fin d → ℤ) × (Fin d → ℤ)) :=
  ∑ i, ((v.1 i : ℚ) + (v.2 i : ℚ) * Y i (ρ p j a)) • α i

def carries (Y : Fin d → H p j → ℚ) (α : Fin d → ℝ) (a : J p j) (m : ℕ) :=
  (coeff d (m+m+6) ×ˢ coeff d (m+m+6)).image (scalarError Y α a)

def carryBits (m : ℕ) := (m+m+6+2)*m + (m+m+6+2)*m

lemma carries_size (hd : d ≤ m) (Y : Fin d → H p j → ℚ) (α : Fin d → ℝ) (a : J p j) :
    Few (carryBits m) (carries Y α a m) :=
  (((coeff_size d _).pair (coeff_size d _)).image _).mono
    (Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ hd))

lemma delta_sum {G : Type} [AddCommGroup G] {I : Type} [Fintype I]
    (f : I → G → ℚ) (α : I → ℝ) (z : Box G) :
    delta (fun x => ∑ i, f i x • α i) z = ∑ i, delta (f i) z • α i := by
  simp only [delta,alt,sub_smul,Finset.sum_sub_distrib]

lemma plane_sum {G : Type} [AddCommGroup G] {I : Type} [Fintype I]
    (f : I → G → ℚ) (α : I → ℝ) (x b c : G) :
    plane (fun t => ∑ i, f i t • α i) x b c = ∑ i, plane (f i) x b c • α i := by
  simp only [plane,sub_smul,Finset.sum_sub_distrib]

variable [NeZero p]

lemma sum_carry (hX : ∀ i, Char m (X i)) (hY : ∀ i, Char m (Y i))
    (hi : ∀ i a, Whole (ell i a + X i a)) (hb : ∀ i a, |ell i a| ≤ (2:ℚ)^m)
    (α : Fin d → ℝ) (x a b c : J p j) :
    ∃ e ∈ carries Y α a m, delta (Zsum X Y α) (x,a,b,c) =
      -plane (fun u => productRows X Y ell α (ρ p j a) (ρ p j u)) x b c + e := by
  choose r s hr hs he using fun i =>
    carry_general (hX i) (hY i) x a b c (hi i (ρ p j a)) (hb i _)
  refine ⟨scalarError Y α a (r,s),mem_image_of_mem (scalarError Y α a) (mem_product.mpr
    ⟨coeff_mem hr,coeff_mem hs⟩),?_⟩
  let F := fun i u => mult (X i) a (ell i (ρ p j a)) u * Y i (ρ p j u)
  have h (u) : productRows X Y ell α (ρ p j a) (ρ p j u) = ∑ i, F i u • α i := by
    simp only [productRows,F,mult,map_add]
  simp_rw [h]
  unfold Zsum
  rw [delta_sum (fun i => Z (X i) (Y i)),plane_sum F,scalarError,
    ← sum_neg_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [he i]
  simp only [F,add_smul,neg_smul,add_assoc]

#print axioms sum_carry

end Cyclic.Partners.Strip
end
