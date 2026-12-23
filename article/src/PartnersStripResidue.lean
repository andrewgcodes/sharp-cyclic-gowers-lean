import PartnersStripDefs

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] {p j m : ℕ}
  {X Y : H p j → ℚ} {x y : ℚ}

def Whole (x : ℚ) := ∃ a : ℤ, x = (a:ℚ)

lemma Whole.zero : Whole 0 := ⟨0,by simp⟩
lemma Whole.add (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by simp⟩

lemma Whole.sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by simp⟩

lemma Whole.neg (hx : Whole x) : Whole (-x) := by
  simpa only [zero_sub] using Whole.zero.sub hx

lemma Whole.mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by simp⟩

lemma Whole.sum {I : Type} [Fintype I] (f : I → ℚ) (h : ∀ i, Whole (f i)) :
    Whole (∑ i, f i) := by
  unfold Whole at h
  choose a ha using h
  exact ⟨∑ i, a i,by simp only [ha,Int.cast_sum]⟩

lemma Whole.fract (t : ℚ) : Whole (Int.fract t - t) :=
  ⟨-⌊t⌋,by rw [Int.fract_sub_self,Int.cast_neg]⟩

def circle : ℚ →+ AddCircle (1:ℚ) :=
  AddMonoidHom.mk' (fun x => (x : AddCircle (1:ℚ))) (fun x y => AddCircle.coe_add _ x y)

lemma whole_iff (t : ℚ) : Whole t ↔ circle t = 0 := (Short.Lift.int_iff _).symm

def Char.hom {f : G → ℚ} (hf : Char m f) : G →+ AddCircle (1:ℚ) :=
  AddMonoidHom.mk' (fun x => circle (f x)) (by
    intro x y
    have h := (whole_iff _).mp (hf.2.2 x y)
    rw [defect,map_sub,map_add,sub_eq_zero] at h
    exact h.symm)

lemma annihilate (p j : ℕ) (x : H p j) : p • x = 0 := by
  funext i
  simp [nsmul_eq_mul]

lemma Char.times (hX : Char m X) (x : H p j) : Whole ((p:ℚ)*X x) := by
  rw [whole_iff,← nsmul_eq_mul,map_nsmul]
  change p • hX.hom x = 0
  rw [← map_nsmul,annihilate,map_zero]

lemma Char.plane_int {f : G → ℚ} (hf : Char m f) (x b c : G) :
    Whole (plane f x b c) := by
  have h : plane f x b c = defect f x b - defect f (x+c) b := by
    unfold plane defect
    rw [show x+c+b=x+b+c by abel]
    abel
  rw [h]
  exact Whole.sub (hf.2.2 _ _) (hf.2.2 _ _)

theorem ρ_expand [NeZero p] (z : J p j) :
    ρ p j z = ∑ i, (z i).val • (Pi.single i 1 : H p j) := by
  have hz : z = ∑ i, (z i).val • (Pi.single i 1 : J p j) := by
    simpa only [← Pi.single_smul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
      using (univ_sum_single z).symm
  have hsingle (i : Fin j) : ρ p j (Pi.single i 1) = Pi.single i 1 := by
    funext k
    by_cases he : k = i
    · subst k; simp [ρ]
    · simp [ρ,he]
  conv_lhs => rw [hz,map_sum]
  simp only [map_nsmul,hsingle]

theorem Char.represent [NeZero p] (hX : Char m X) (z : J p j) :
    Whole (X (ρ p j z) - X₀ X z) := by
  rw [whole_iff,map_sub,sub_eq_zero]
  change hX.hom (ρ p j z) = _
  rw [ρ_expand, X₀,map_sum,map_sum]
  simp only [map_nsmul]
  rfl

theorem Char.multiple [NeZero p] (hX : Char m X)
    (u v : J p j) (hy : Whole ((p:ℚ)*y)) : Whole (defect (X₀ X) u v * y) := by
  unfold defect X₀
  rw [← sum_add_distrib,← sum_sub_distrib,sum_mul]
  apply Whole.sum
  intro i
  simp only [Pi.add_apply,nsmul_eq_mul]
  rcases lt_or_ge ((u i).val + (v i).val) (p^2) with h|h
  · rw [ZMod.val_add_of_lt h,Nat.cast_add,add_mul,sub_self,zero_mul]
    exact Whole.zero
  · rw [ZMod.val_add_of_le h,Nat.cast_sub h,Nat.cast_add,Nat.cast_pow]
    convert (hX.times (Pi.single i 1)).mul hy using 1
    ring

#print axioms Char.represent
#print axioms Char.multiple

end Cyclic.Partners.Strip
end
