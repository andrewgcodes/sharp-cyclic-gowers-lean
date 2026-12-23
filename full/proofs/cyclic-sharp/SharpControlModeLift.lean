import SharpControlModeCentre

/-! Right inverses in the central layers, including the case where the
last character is redundant. The nonlinear shift in that component
is itself the top character applied to a vector, even when χ = 0. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Transfer Finset Module
open scoped Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (χ : Z (count G 3))
  (l₀ : MidFreq G) {W : Submodule ℚ (LabelQ G)} (β : Nil.FinBasis W)

def centerLinear : Vec d →ₗ[ℝ] (Row G W → ℝ) := LinearMap.pi fun i =>
  match i with
  | none => (pairing l₀).comp (part G 2) + (pairing χ).comp (part G 3)
  | some j => (testRow (β j).val).comp (part G 2)

lemma center_vert (x : Middle G) (z : Top G) :
    center G χ l₀ β (V G x z) = centerLinear G χ l₀ β (V G x z) := by
  have h : V G x z = point G 0 x z := by simp [point,s]
  rw [h]
  funext i
  cases i <;> simp [center,centerLinear,middle,C,s]

lemma linear_vert (x : Vec d) :
    centerLinear G χ l₀ β (V G (part G 2 x) (part G 3 x)) = centerLinear G χ l₀ β x := by
  have h : V G (part G 2 x) (part G 3 x) = point G 0 (part G 2 x) (part G 3 x) := by
    simp [point,s]
  rw [h]
  funext i
  cases i <;> simp [centerLinear]

def topShift (t : Horiz G) : Top G :=
  (3:ℝ)⁻¹ • F G t t + (6:ℝ)⁻¹ • F G (-t) (-t)

lemma topShift_pair (t : Horiz G) : pairing χ (topShift G t) = q G χ t := by
  rw [topShift,map_add,map_smul,map_smul,q,H,H]
  simp only [smul_eq_mul];ring

lemma center_image (g : Vec d) :
    center G χ l₀ β g =
      centerLinear G χ l₀ β (point G 0 (middle G g) (part G 3 g - topShift G (part G 1 g))) := by
  funext i
  cases i <;> simp [center,centerLinear,topShift_pair,add_sub_assoc]

lemma rational_lift {k : ℕ} {x : Vec (count G k)} (hx : RatVec x) :
    RatVec (lift G k x) := by
  intro i
  rw [lift_apply]
  split
  · exact hx _
  exact ⟨0,by simp⟩

lemma rational_point (x : Vec d) (hx : RatVec x) :
    RatVec (V G (part G 2 x) (part G 3 x)) := by
  have hp (k : ℕ) : RatVec (part G k x) := fun i => hx (place G k i).val
  exact fun i => IsQ.add (rational_lift G (hp 2) i) (rational_lift G (hp 3) i)

theorem center_lifts :
    ∃ Z : Row G W → Vec d, (∀ i, RatVec (Z i)) ∧ (∀ i, G.level 2 (Z i)) ∧
      ∀ g, (∑ i, center G χ l₀ β g i • center G χ l₀ β (Z i)) = center G χ l₀ β g := by
  let L := centerLinear G χ l₀ β
  have hL (j : Fin d) (i : Row G W) : IsQ (L (axis j 1) i) := by
    have h := weighted_center G χ l₀ β i
    have hx := h.rational (rational_point G _ (axis_rat j))
    rw [center_vert,linear_vert] at hx
    exact hx
  obtain ⟨Z,hZ,he⟩ := lift_rows L hL
  let Z' := fun i => V G (part G 2 (Z i)) (part G 3 (Z i))
  refine ⟨Z',fun i => rational_point G _ (hZ i),fun _ => level_V _ _ _,fun g => ?_⟩
  have hv (i) : center G χ l₀ β (Z' i) = L (Z i) :=
    (center_vert _ _ _ _ _ _).trans (linear_vert _ _ _ _ _)
  simp only [hv,center_image G χ l₀ β g]
  exact he _

#print axioms center_image
#print axioms center_lifts
end Cyclic.Sharp.Vertical.SparseChart
