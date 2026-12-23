import PartnersStripSizes

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] [Fintype G] {V : Type} [AddCommGroup V]
  {a b d k l m n p : ℕ} {f g : G → ℝ} {B U : G → G → ℝ}
  {F R : Finset (G → ℝ)} {D : Finset ℝ} {T : G → Finset ℝ}
  {P : Fin d → G → ℝ} {ω : G → G → Fin d → ℤ} {ψ : G → Fin d → ℚ}


open Short.Lift

def imageMetric (G : Type) [Fintype G] (n : ℕ) : Balls (G → ℝ) where
  near t f := Few (n*t) (values f)
  zero := by
    intro t
    exact (Few.one 0).values_of (fun x => mem_singleton_self _) |>.mono (Nat.zero_le _)
  inv := by
    intro t f hf
    exact (hf.image Neg.neg).values_of fun x => mem_image_of_mem _ (value_mem f x)
  mono := fun h hf => hf.mono (Nat.mul_le_mul_left _ h)
  triangle := by
    intro s t f g hf hg
    rw [mul_add]
    exact (hf.add hg).values_of (fun x => add_mem_add (value_mem f x) (value_mem g x))

omit [AddCommGroup G] in
lemma image_stable (n : ℕ) : Stable (imageMetric G n) := by
  intro r t f hf
  change Few _ _ at hf
  exact (hf.image (fun x => r • x)).values_of fun x => mem_image_of_mem _ (value_mem f x)

def Matches (n : ℕ) (B : G → G → ℝ) (F : Finset (G → ℝ)) : Prop :=
  ∀ a b, ∃ u ∈ F, Few n (values (B a + B b - B (a+b) - u))

lemma covered_rows (hf : Few n F) (h : Matches n B F) :
    covered (imageMetric G n) (fun _ => True) B ((2:ℝ)^n) := by
  refine ⟨?_,F.card,hf,?_⟩
  · rw [num_univ]
    exact div_le_self (size_nonneg _) (one_le_pow₀ (by norm_num))
  intro a
  refine ⟨fun i => B a - (F.equivFin.symm i).val,?_⟩
  intro x y _ _ hxy
  obtain ⟨u,hu,he⟩ := h a y
  rw [sub_eq_iff_eq_add.mp hxy] at *
  refine ⟨F.equivFin ⟨u,hu⟩,?_⟩
  simp only [Equiv.symm_apply_apply]
  rw [show B (a+y)-B y-(B a-u) = -(B a+B y-B (a+y)-u) by abel]
  apply (imageMetric G n).inv
  change Few (n*1) _
  rw [mul_one]
  exact he

/-- Each row gets one centre correction, two fixed row labels from the
defect identities, and one variable label from the original palette. -/
theorem correct_rows (hf : Few n F) (h : Matches n B F)
    (hc : Correction n B U) (hb : ∀ a, LowDefect n (B a))
    (hd : ∀ f ∈ F, LowDefect n f) (ht : ∀ h, Few n (T h))
    (hrow : ∀ h, rowEquation (Cube.deriv g h) (B h) F (T h)) :
    ∃ (R : Finset (G → ℝ)) (V : G → Finset ℝ),
      Few (360388*n) R ∧ (∀ f ∈ R, LowDefect (8*n) f) ∧
      (∀ h, Few (3*n) (V h)) ∧ ∀ h, rowEquation (Cube.deriv g h) (U h) R (V h) := by
  obtain ⟨_,X,Z,hX,hZ,hc⟩ := hc
  let C := X.image (fun t => B t - Z t)
  let R := C + F - F + F
  rw [← pow_mul] at hX
  have hC : Few (n*360385) C := Few.image hX _
  have hr : Few (360388*n) R := (((hC.add hf).minus hf).add hf).mono (by omega)
  have hdef : ∀ f ∈ R, LowDefect (8*n) f := by
    intro f hf
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hf
    obtain ⟨w,hw,y,hy,rfl⟩ := mem_sub.mp hu
    obtain ⟨c,hc,x,hx,rfl⟩ := mem_add.mp hw
    obtain ⟨t,_,rfl⟩ := mem_image.mp hc
    have hz := LowDefect.differences hb (hZ t)
    exact (((((hb t).sub hz).add (hd x hx)).sub (hd y hy)).add (hd v hv)).mono (by omega)
  have hex (a) : ∃ V, Few (3*n) V ∧ rowEquation (Cube.deriv g a) (U a) R V := by
    obtain ⟨t,ht',x,y,ha,he⟩ := hc a
    obtain ⟨p,hp,h₁⟩ := h a y
    obtain ⟨q,hq,h₂⟩ := h t x
    refine ⟨_,((h₁.minus h₂).add (ht a)).mono (by omega),?_⟩
    intro z
    obtain ⟨r,hr,w,hw,heq⟩ := H6.row_choice (hrow a) z
    have hpr : B t - Z t + p - q + r ∈ R :=
      add_mem_add (sub_mem_sub (add_mem_add (mem_image_of_mem _ ht') hp) hq) hr
    have hvs := add_mem_add (sub_mem_sub (value_mem (B a+B y-B (a+y)-p) z)
      (value_mem (B t+B x-B (t+x)-q) z)) hw
    refine mem_add.mpr ⟨_,at_mem hpr z,_,hvs,?_⟩
    rw [he,ha,show Cube.deriv g a z = r z + w + B a z from sub_eq_iff_eq_add.mp heq]
    simp only [Pi.add_apply,Pi.sub_apply]
    abel
  choose V hV heq using hex
  exact ⟨R,V,hr,hdef,hV,heq⟩

#print axioms covered_rows
#print axioms correct_rows

end Cyclic.Partners.Strip
end
