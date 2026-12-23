import SharpDenomGaugeAlgebra
import Mathlib.Topology.Instances.RealVectorSpace

/-! The nonlinear part of R becomes odd separately on the radical.
Taking the even part under simultaneous negation identifies the resulting
bilinear expression explicitly on the whole real cover. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))
variable (U : Split (M G χ))
open scoped Matrix


open LinearMap (BilinForm)

variable {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)} {z : Horiz G}

theorem H_continuous : Continuous (fun v : Horiz G × Horiz G => H G χ v.1 v.2) := by
  have hs := (lift G 1).continuous_of_finiteDimensional
  exact (pairing χ).continuous_of_finiteDimensional.comp
    ((part G 3).continuous_of_finiteDimensional.comp
      (G.continuous_mul.comp ((hs.comp continuous_fst).prodMk (hs.comp continuous_snd))))

theorem R_continuous_right (h : Horiz G) : Continuous (R G χ h) := by
  have hu := (H_continuous G χ).comp
    (continuous_const (y := h) |>.prodMk (continuous_id (X := Horiz G)))
  have hv := (H_continuous G χ).comp
    ((continuous_id (X := Horiz G)).prodMk (continuous_const (y := h)))
  have hs := (lift G 1).continuous_of_finiteDimensional
  have hc : Continuous (fun t => C G t t) :=
    (part G 2).continuous_of_finiteDimensional.comp (G.continuous_mul.comp (hs.prodMk hs))
  have hd : Continuous (fun t => pairing χ (D G h (C G t t))) := by
    simp only [← Dlinear_apply]
    exact (pairing χ).continuous_of_finiteDimensional.comp
      ((Dlinear G h).continuous_of_finiteDimensional.comp hc)
  exact (hu.sub hv).add (hd.div_const 2)

def Rlinear (h : Horiz G) : kernel G χ →L[ℝ] ℝ :=
  let f := AddMonoidHom.mk' (fun t : kernel G χ => R G χ h t.val)
    (fun x y => R_add_right G χ h x.property y.property)
  f.toRealLinearMap ((R_continuous_right G χ h).comp continuous_subtype_val)

theorem Rlinear_apply (h : Horiz G) (t : kernel G χ) : Rlinear G χ h t = R G χ h t.val := rfl

def evenA : BilinForm ℝ (Horiz G) := H₂form G χ - (H₂form G χ).flip

theorem evenA_eq {x y : Horiz G} (hx : x ∈ kernel G χ) (hy : y ∈ kernel G χ) :
    evenA G χ x y = A G χ x y :=
  AForm_apply G χ ⟨x,hx⟩ ⟨y,hy⟩

theorem evenA_skew (x y : Horiz G) : evenA G χ x y = -evenA G χ y x := by
  change H₂form G χ x y - H₂form G χ y x = -(H₂form G χ y x - H₂form G χ x y)
  rw [neg_sub]

theorem R_even (h : Radical G χ W T) (hz : z ∈ T) (x : Horiz G) :
    R G χ x z = evenA G χ x z := by
  have h₁ := R_add_left G χ h hz x (-x)
  have h₂ := R_add_right G χ (-x) (h.passive hz) ((kernel G χ).neg_mem (h.passive hz))
  have he : R G χ (-x) (-z) = R G χ x z := by
    have h₀ (t) : R G χ 0 t = 0 := by simp [R,A]
    have h₃ (t) : R G χ t 0 = 0 := by simp [R,A,C,s]
    rw [add_neg_cancel,h₀] at h₁
    rw [add_neg_cancel,h₃] at h₂
    linarith only [h₁,h₂]
  have hc : C G (-z) (-z) = C G z z := by
    simp only [← Clinear_apply,map_neg,LinearMap.neg_apply,neg_neg]
  have hd (v) : D G (-x) v = -D G x v := by
    rw [← Dlinear_apply,map_neg,LinearMap.neg_apply,Dlinear_apply]
  simp only [R,A,hc,hd,map_neg] at he
  change R G χ x z = H₂form G χ x z - H₂form G χ z x
  simp only [R,A,H₂form_apply,H₂]
  linarith only [he]

def obstruction (l₀ : MidFreq G) : BilinForm ℝ (Horiz G) :=
  (LinearMap.llcomp ℝ (Horiz G) (Middle G) ℝ (pairing l₀)).comp (Blinear G) + evenA G χ

theorem obstruction_apply (l₀ : MidFreq G) (x y : Horiz G) :
    obstruction G χ l₀ x y = pairing l₀ (B G x y) + evenA G χ x y := by
  rw [← Blinear_apply]
  rfl

theorem obstruction_skew (l₀ : MidFreq G) (x y : Horiz G) :
    obstruction G χ l₀ x y = -obstruction G χ l₀ y x := by
  rw [obstruction_apply,obstruction_apply,C_skew G x y,map_neg,evenA_skew G χ x y,neg_add]

/-- A bilinear extension of b from second arguments in T. -/
def gaugeForm (l₀ : MidFreq G) : BilinForm ℝ (Horiz G) :=
  LinearMap.comp (obstruction G χ l₀) (actPart G χ U) +
    (2:ℝ)⁻¹ • (LinearMap.comp (obstruction G χ l₀) (passPart G χ U))

theorem gaugeForm_apply (l₀ : MidFreq G) (n z : Horiz G) :
    gaugeForm G χ U l₀ n z = obstruction G χ l₀ (actPart G χ U n) z +
      obstruction G χ l₀ (passPart G χ U n) z / 2 := by
  rw [div_eq_inv_mul]
  rfl

theorem gaugeB_bilinear (h : Radical G χ W T) (hz : z ∈ T)
    (l₀ : MidFreq G) (n : Horiz G) :
    gaugeB G χ U l₀ n z = gaugeForm G χ U l₀ n z := by
  simp only [gaugeB]
  rw [gaugeForm_apply,obstruction_skew G χ l₀ (passPart G χ U n) z,
    obstruction_apply,obstruction_apply,R_even G χ h hz,evenA_eq G χ (h.passive hz) (pass_mem _ _ _ _)]
  ring

theorem gaugeB_skew (h : Radical G χ W T) (hz : z ∈ T) {w : Horiz G} (hw : w ∈ T)
    (l₀ : MidFreq G) :
    gaugeB G χ U l₀ z w - gaugeB G χ U l₀ w z =
      pairing l₀ (B G z w) + A G χ z w := by
  rw [gaugeB_bilinear G χ U h hw,gaugeB_bilinear G χ U h hz,gaugeForm_apply,gaugeForm_apply,
    act_of_mem G χ U (h.passive hz),act_of_mem G χ U (h.passive hw),
    pass_of_mem G χ U (h.passive hz),pass_of_mem G χ U (h.passive hw),
    map_zero,LinearMap.zero_apply,LinearMap.zero_apply,obstruction_skew G χ l₀ w z,
    obstruction_apply,evenA_eq G χ (h.passive hz) (h.passive hw)]
  ring

#print axioms Rlinear_apply
#print axioms R_even
#print axioms gaugeB_bilinear
#print axioms gaugeB_skew
end Cyclic.Sharp.Vertical
end
