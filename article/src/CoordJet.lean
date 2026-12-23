import CoordGeometry
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A few second derivative identities for the Lie bracket computation. -/
noncomputable section
namespace Cyclic.Coord
open scoped ContDiff
set_option autoImplicit false

namespace Jet
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E → F} {g : F → H}

def D (f : E → F) (x v : E) := fderiv ℝ f x v

def J (f : E → F) (a b : E) := D (fun x => D f x b) 0 a

lemma diff (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f := hf.differentiable (by simp)

lemma smooth_D (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (fun x => D f x v) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma D_comp (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (x v : E) :
    D (g ∘ f) x v = D g (f x) (D f x v) := by
  rw [D,fderiv_comp _ (diff hg _) (diff hf _)]
  rfl

lemma D_pair {h : E → H} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (x v : E) :
    D (fun y => (f y,h y)) x v = (D f x v,D h x v) := by
  rw [D,((diff hf x).hasFDerivAt.prodMk (diff hh x).hasFDerivAt).fderiv]
  rfl

@[simp] lemma D_id (x v : E) : D id x v = v := by simp [D]
@[simp] lemma D_const (b : F) (x v : E) : D (fun _ => b) x v = 0 := by simp [D]

lemma J_eq (hf : ContDiff ℝ ∞ f) (a b : E) :
    J f a b = fderiv ℝ (fderiv ℝ f) 0 a b := by
  have h := diff (hf.fderiv_right (m := ∞) (by simp))
  unfold J D
  rw [fderiv_clm_apply (h _) (differentiableAt_const b)]
  simp

lemma J_symm (hf : ContDiff ℝ ∞ f) (a b : E) : J f a b = J f b a := by
  rw [J_eq hf,J_eq hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)) _ _

lemma J_comp (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) (a b : E) :
    J (g ∘ f) a b =
      D g 0 (J f a b) + J g (D f 0 a) (D f 0 b) := by
  have h := diff (hg.fderiv_right (m := ∞) (by simp))
  have hu := diff (smooth_D hf b)
  rw [J_eq hg]
  unfold J
  simp only [D_comp hg hf]
  have hh := fderiv_clm_apply ((h (f 0)).comp 0 (diff hf 0)) (hu 0)
  change D (fun x => ((fderiv ℝ g ∘ f) x) (D f x b)) 0 a = _
  rw [D,hh,fderiv_comp 0 (h _) (diff hf _)]
  simp [h0,D]

lemma J_pair {h : E → H} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (a b : E) :
    J (fun y => (f y,h y)) a b = (J f a b,J h a b) := by
  simp only [J,D_pair hf hh]
  exact D_pair (smooth_D hf b) (smooth_D hh b) _ _

@[simp] lemma J_id (a b : E) : J id a b = 0 := by simp [J]
@[simp] lemma J_const (c : F) (a b : E) : J (fun _ => c) a b = 0 := by simp [J]

lemma D_left (f : E × F → H) (hf : ContDiff ℝ ∞ f) (x u : E) (y : F) :
    D (fun z => f (z,y)) x u = D f (x,y) (u,0) := by
  simpa only [Function.comp_def,D_pair (f := id) contDiff_id contDiff_const,D_id,D_const]
    using! D_comp hf (contDiff_id.prodMk (contDiff_const (c := y))) x u

lemma D_right (f : E × F → H) (hf : ContDiff ℝ ∞ f) (x : E) (y v : F) :
    D (fun z => f (x,z)) y v = D f (x,y) (0,v) := by
  simpa only [Function.comp_def,D_pair contDiff_const (h := id) contDiff_id,D_id,D_const]
    using! D_comp hf ((contDiff_const (c := x)).prodMk contDiff_id) y v

lemma J_right (f : E × F → H) (hf : ContDiff ℝ ∞ f) (u v : F) :
    J (fun z => f (0,z)) u v = J f (0,u) (0,v) := by
  simp only [J,D_right f hf]
  exact D_right (fun z => D f z (0,v)) (smooth_D hf _) _ _ _

lemma J_mixed (f : E × F → H) (hf : ContDiff ℝ ∞ f) (u : E) (v : F) :
    D (fun x => D (fun y => f (x,y)) 0 v) 0 u = J f (u,0) (0,v) := by
  simp only [D_right f hf]
  exact D_left (fun z => D f z (0,v)) (smooth_D hf _) _ _ _

end Jet
#print axioms Jet.J_comp
#print axioms Jet.J_mixed
end Cyclic.Coord
