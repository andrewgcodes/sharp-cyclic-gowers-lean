import OrdersDescentFlagCount

/-! One deterministic tuple on the entire group. Taking defects and
taking translated edges both yield integral states with the same
bound on the number of joint values. -/
noncomputable section
namespace Cyclic.Orders.Flag.Recover
open NearFour NearFour.Exact NearFour.Exact.Fast
open Nil (integral integral_zero)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m d u q M n : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
    {Z : ZMod p → Vec m} {B W : ℝ} (P : Projection γ χ u q B W M)

def base (Z : ZMod p → Vec m) (x : ZMod p) := Fast.point P x (Z x)

def tuple (Z : ZMod p → Vec m) (x : ZMod p) :=
  pack P.R P.dual (base P Z x)

def offset (Z : ZMod p → Vec m) (v : ZMod p × ZMod p) :=
  base P Z v.2 - Fast.point P v.2 (edge Z v.1 v.2)

def corr (Z : ZMod p → Vec m) (s h : ZMod p) :=
  -pack P.R P.dual (offset P Z (s,h))

def readout : Vec (dim m u q) →ₗ[ℝ] State m :=
  (Fast.read P).comp (pack P.R P.dual).symm.toLinearMap

def visible : Vec (dim m u q) →ₗ[ℝ] Vec m :=
  (LinearMap.fst ℝ _ _).comp (readout P)

def active : Vec (dim m u q) →ₗ[ℝ] Vec m :=
  (LinearMap.snd ℝ _ _).comp (readout P)

@[simp] lemma readout_pack (x : Bundle m u q) :
    readout P (pack P.R P.dual x) = Fast.read P x := by simp [readout]

lemma vis_sub (x y : Bundle m u q) : vis (x-y) = vis x - vis y := by
  simp only [vis,Prod.fst_sub,map_sub]

lemma short_sub {x y : Bundle m u q} {a b : ℝ} (hx : Short x a) (hy : Short y b) :
    Short (x-y) (a+b) := by
  rw [sub_eq_add_neg]
  apply hx.add
  have he : aux (-y) = -aux y := by simp only [aux,Prod.fst_neg,map_neg,Prod.snd_neg]
  simpa only [Short,he,Prod.snd_neg,Prod.fst_neg,norm_neg] using! hy

lemma edge_eq (Z : ZMod p → Vec m) (s h) :
    tuple P Z h + corr P Z s h = pack P.R P.dual (Fast.point P h (edge Z s h)) := by
  rw [corr,offset,tuple,map_sub,neg_sub,add_sub_cancel]

lemma edge_vis (Z : ZMod p → Vec m) (s h) :
    visible P (tuple P Z h + corr P Z s h) = edge Z s h := by
  rw [edge_eq]
  change (readout P (pack P.R P.dual (Fast.point P h (edge Z s h)))).1 = edge Z s h
  rw [readout_pack]
  exact point_vis P _ _

lemma base_fit (hc : ∀ x, Congruent γ x (Z x)) (x) : Fits P x (base P Z x) :=
  point_fit P _ _ (chars_int (hc x))

variable [NeZero p]

lemma raw_defect (hc : ∀ x, Congruent γ x (Z x)) (x : ZMod p × ZMod p) :
    IntegralState P (defect (base P Z) x) :=
  difference ((base_fit P hc x.1).add (base_fit P hc x.2)) (base_fit P hc _)

lemma raw_offset (hz : Lifts n Z) (hc : ∀ x, Congruent γ x (Z x)) (x : ZMod p × ZMod p) :
    IntegralState P (offset P Z x) := by
  apply difference (base_fit P hc _)
  apply point_fit
  convert Guard.iadd (Guard.edge_int hz x.1 x.2) (chars_int (hc x.2)) using 1
  abel

theorem affine (hc : ∀ x, Congruent γ x (Z x)) : AffineLift (tuple P Z) := by
  intro x y
  rw [tuple,tuple,tuple,← map_add,← map_sub]
  exact (raw_defect P hc (x,y)).pack

theorem integer (hz : Lifts n Z) (hc : ∀ x, Congruent γ x (Z x)) (s h) :
    integral (corr P Z s h) := Guard.ineg (raw_offset P hz hc (s,h)).pack

theorem regular (hz : Lifts n Z) (hc : ∀ x, Congruent γ x (Z x)) :
    Regular (n+2*(u+q+q)) (tuple P Z) := by
  have ht (x : ZMod p × ZMod p) : vis (defect (base P Z) x) ∈ Cube.values (defect Z) := by
    simp only [defect,base,vis_sub,vis_add,point_vis]
    exact Cube.value_mem (defect Z) x
  have hs (x : ZMod p × ZMod p) : Short (defect (base P Z) x) (3/2) :=
    (short_sub ((point_short P _ _).add (point_short P _ _)) (point_short P _ _)).mono (by norm_num)
  have he : defect (tuple P Z) = fun x => pack P.R P.dual (defect (base P Z) x) := by
    ext x
    simp only [tuple,defect,map_add,map_sub]
  rw [Regular,he]
  exact count _ _ (raw_defect P hc) hs ht hz

theorem corr_card (hz : Lifts n Z) (hc : ∀ x, Congruent γ x (Z x)) :
    (Cube.values (Function.uncurry (corr P Z))).card ≤ 2^(n+2*(u+q+q)) := by
  have ht (x : ZMod p × ZMod p) : vis (offset P Z x) ∈ Cube.values (defect Z) := by
    rw [offset,vis_sub,base,point_vis,point_vis,show Z x.2 - edge Z x.1 x.2 = defect Z x by
      unfold defect edge; abel]
    exact Cube.value_mem _ _
  have hs (x : ZMod p × ZMod p) : Short (offset P Z x) (3/2) :=
    (short_sub (point_short P _ _) (point_short P _ _)).mono (by norm_num)
  exact count (fun v => -pack P.R P.dual v) _ (raw_offset P hz hc) hs ht hz

theorem blocks (hz : Lifts n Z) (hc : ∀ x, Congruent γ x (Z x)) (s h) :
    Cubic.Blocks (smallActive γ χ W) M (active P (tuple P Z h + corr P Z s h)) := by
  rw [edge_eq]
  change Cubic.Blocks _ _ (readout P _).2
  rw [readout_pack]
  exact point_blocks P hz hc s h

#print axioms affine
#print axioms regular
#print axioms corr_card
#print axioms blocks
end Cyclic.Orders.Flag.Recover
end
