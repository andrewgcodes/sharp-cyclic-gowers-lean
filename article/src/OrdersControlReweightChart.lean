import OrdersControlReweightDefs
import OrdersCoordLogGroup
import OrdersDenomFrameScale

/-!
# Transport of the logarithmic law and the full lattice

The rational basis need not be integral. Common denominators control
both the projection of the old lattice and multiples of the new axes.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Reweight.Chart
open Sharp.Vertical
set_option autoImplicit false
variable {d s : ℕ} {P : ℕ → Submodule ℚ (VecQ d)} (B : Chart P s)

def toBasis := extendQ B.f.toLinearMap
def fromBasis := extendQ B.f.symm.toLinearMap

@[simp] theorem to_from (x : Vec d) : B.toBasis (B.fromBasis x) = x :=
  extendQ_right (f := B.f.toLinearMap) (g := B.f.symm.toLinearMap) B.f.apply_symm_apply x

@[simp] theorem from_to (x : Vec d) : B.fromBasis (B.toBasis x) = x :=
  extendQ_right (f := B.f.symm.toLinearMap) (g := B.f.toLinearMap) B.f.symm_apply_apply x

theorem from_col (i : Fin d) : B.fromBasis (axis i 1) = realQ (B.f.symm (Pi.single i 1)) := by
  rw [← realQ_unit,fromBasis,extendQ_apply];rfl

theorem row_zero {n : ℕ} {x : Vec d} (hx : x ∈ realSpace (P n)) (i : Fin d)
    (hi : B.w i < n) : B.toBasis x i = 0 := by
  let A := (LinearMap.proj i : Vec d →ₗ[ℝ] ℝ).comp B.toBasis
  have h : realSpace (P n) ≤ A.ker := by
    apply realSpace_le
    intro y hy
    change extendQ B.f.toLinearMap (realQ y) i = 0
    rw [extendQ_apply]
    change (B.f y i : ℝ) = 0
    rw [B.row n y hy i hi,Rat.cast_zero]
  exact h hx

lemma from_sum (x : Vec d) : B.fromBasis x = ∑ i, x i • B.fromBasis (axis i 1) := by
  conv_lhs => rw [← unit_expansion x,map_sum]
  simp only [map_smul]

theorem layer (hP : Antitone P) (n : ℕ) (x : Vec d) :
    (∀ i, B.w i < n → B.toBasis x i = 0) ↔ x ∈ realSpace (P n) := by
  refine ⟨fun h => ?_,fun h => B.row_zero h⟩
  have he := B.from_sum (B.toBasis x)
  rw [B.from_to] at he
  rw [he]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : B.w i < n
  · rw [h i hi,zero_smul];exact Submodule.zero_mem _
  rw [B.from_col]
  exact Submodule.smul_mem _ _ (realSpace_mem (hP (le_of_not_gt hi) (B.col i)))

variable (G : Model d)

def op (x y : Vec d) := B.toBasis (G.logMul (B.fromBasis x) (B.fromBasis y))

lemma op_assoc (x y z : Vec d) :
    B.op G (B.op G x y) z = B.op G x (B.op G y z) := by
  simp only [op,B.from_to,G.logMul_assoc]

lemma op_line (x : Vec d) (a b : ℝ) : B.op G (a • x) (b • x) = (a+b) • x := by
  rw [op,map_smul,map_smul,G.logMul_line,map_smul,B.to_from]

@[simp] lemma op_zero (x : Vec d) : B.op G x 0 = x := by simp [op]
@[simp] lemma zero_op (x : Vec d) : B.op G 0 x = x := by simp [op]

def lattice : Set (Vec d) := B.fromBasis ⁻¹' G.logLattice

lemma denominator : ∃ q : ℕ, 0 < q ∧
    ∀ x ∈ B.lattice G, integral ((q:ℝ) • x) := by
  obtain ⟨a,ha,he⟩ := G.logLat.denom
  obtain ⟨b,hb,hb'⟩ := GridScale.extend_denom B.f.toLinearMap
  refine ⟨b*a,Nat.mul_pos hb ha,fun x hx => ?_⟩
  have ht : integral ((b:ℝ) • B.toBasis ((a:ℝ) • B.fromBasis x)) :=
    hb' _ (he _ hx)
  rw [map_smul,B.to_from,← mul_smul,← Nat.cast_mul] at ht
  exact ht

lemma axes (i : Fin d) : ∃ q : ℕ, 0 < q ∧ axis i (q:ℝ) ∈ B.lattice G := by
  obtain ⟨q,hq,h⟩ := G.exp_grid_map B.f.symm.toLinearMap
  refine ⟨q,hq,?_⟩
  change integral (G.exp (B.fromBasis (axis i (q:ℝ))))
  have he : axis i (q:ℝ) = (q:ℝ) • axis i 1 := by funext j;simp [axis,mul_ite]
  rw [he,map_smul]
  exact h _ dvd_rfl _ (integral_unit i)

#print axioms layer
#print axioms denominator
#print axioms axes
end Cyclic.Orders.Nil.Reweight.Chart
