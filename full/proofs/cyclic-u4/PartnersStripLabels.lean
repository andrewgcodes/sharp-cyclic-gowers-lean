import PartnersStripCorrect
import PartnersStripRare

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


def weighted (P : Fin d → G → ℝ) (v : Fin d → ℤ) := ∑ i, v i • P i

def label (I : G → G → G → ℝ) (P : Fin d → G → ℝ)
    (ω : G → G → Fin d → ℤ) (a b x : G) :=
  I (a+b) x - I a (x+b) - I b x + weighted P (ω a b)

def fee (m : ℕ) := 10*m + (m+2)*m

def coeff (d m : ℕ) := Fintype.piFinset (fun _ : Fin d => Icc (-(2^m:ℤ)) (2^m:ℤ))

lemma coeff_mem {v : Fin d → ℤ} (h : ∀ i, (v i).natAbs ≤ 2^m) : v ∈ coeff d m :=
  Fintype.mem_piFinset.mpr (fun i => Few.integer_mem (h i))

lemma coeff_size (d m : ℕ) : Few ((m+2)*d) (coeff d m) :=
  Few.pi (fun _ => Few.integer m)

variable {I : G → G → G → ℝ} {t : G → G → ℝ}

theorem all_labels (hf : Few m F) (hdef : ∀ f ∈ F, LowDefect m f)
    (hi : ∀ a x, I a x ∈ F) (hd : d ≤ m) (hp : ∀ i, LowDefect m (P i))
    (hw : ∀ a b i, (ω a b i).natAbs ≤ 2^m) :
    ∃ L : Finset (G → ℝ), Few (fee m) L ∧ (∀ f ∈ L, LowDefect (fee m) f) ∧
      ∀ a b x, label I P ω a b x ∈ L := by
  let L := F-F-F + (coeff d m).image (weighted P)
  have hmul := Nat.mul_le_mul_left (m+2) hd
  refine ⟨L,(((hf.minus hf).minus hf).add ((coeff_size d m).image (weighted P))).mono ?_,?_,?_⟩
  · unfold fee; omega
  · intro f h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp h
    obtain ⟨u',hu',w,hw,rfl⟩ := mem_sub.mp hu
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu'
    obtain ⟨z,_,rfl⟩ := mem_image.mp hv
    apply ((((hdef x hx).sub (hdef y hy)).sub (hdef w hw)).add (LowDefect.combo hp z)).mono
    have he := Nat.mul_le_mul (Nat.le_add_right m 2) hd
    unfold fee
    omega
  · intro a b x
    exact add_mem_add (sub_mem_sub (sub_mem_sub (hi _ _) (hi _ _)) (hi _ _))
      (mem_image_of_mem _ (coeff_mem (hw _ _)))

def approxError (U : G → G → ℝ) (P : Fin d → G → ℝ)
    (ω : G → G → Fin d → ℤ) (a b : G) := (-1:ℤ) • defect U a b - weighted P (ω a b)

theorem local_labels (hf : Few m F) (hdef : ∀ f ∈ F, LowDefect m f)
    (hi : ∀ a x, I a x ∈ F) (ht : ∀ a, Few m (values (t a)))
    (hU : ∀ a, LowDefect m (U a))
    (he : ∀ a b, Few m (values (approxError U P ω a b)))
    (hrow : ∀ a x, Cube.deriv g a x - U a x = I a x x + t a x) (a b : G) :
    ∃ D : Finset ℝ, Few (fee m) D ∧ ∀ x, label I P ω a b x x ∈ D := by
  let E := approxError U P ω a b
  have h₁ := ((ht (a+b)).minus (ht a)).minus (ht b)
  have h₂ := (Few.minus (L := defects (U a)) (n := m) (hU a) (Few.one (U a b)))
  have h₃ := (LowDefect.union hf hdef).minus (hf.atPt b)
  have h₄ := (((Few.one (0:ℝ)).minus (he a b)).minus ((h₁.add h₂).add h₃))
  refine ⟨_,h₄.mono (by unfold fee; omega),?_⟩
  intro x
  have hm := sub_mem_sub (sub_mem_sub (mem_singleton_self (0:ℝ)) (value_mem E x))
    (add_mem_add (add_mem_add (sub_mem_sub (sub_mem_sub (value_mem (t (a+b)) x)
      (value_mem (t a) (x+b))) (value_mem (t b) x))
      (sub_mem_sub (defect_mem (U a) x b) (mem_singleton_self (U a b))))
      (sub_mem_sub (in_errors (hi a (x+b)) x b) (at_mem (hi a (x+b)) b)))
  have hr := H6.row_identity g U a b x
  rw [hrow,hrow,hrow] at hr
  change defect U a b x = _ at hr
  convert hm using 1
  simp only [E,approxError,neg_smul,one_smul,Pi.sub_apply,Pi.neg_apply,hr,
    label,Pi.add_apply]
  unfold defect
  abel

#print axioms all_labels
#print axioms local_labels

end Cyclic.Partners.Strip
end
