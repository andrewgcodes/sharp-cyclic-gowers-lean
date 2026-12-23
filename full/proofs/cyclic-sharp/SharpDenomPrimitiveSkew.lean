import SharpDenomPrimitiveSkewDefs
import SharpDenomGauge
import SharpDenomNilSelect

/-! The rank of the integral interaction on any primitive subtorus
is exactly the rational rank of the restricted common obstruction. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)
variable (χ : Z (count G 3))
variable {s : ℕ} (l₀ : MidFreq G) (i : Primitive (count G 1) s)
  (hi : i.K ≤ (Mrat G χ).ker)
open scoped Matrix


open Module

def primitiveBasis : Basis (Fin s) ℚ i.K :=
  (Pi.basisFun ℚ (Fin s)).map (LinearEquiv.ofInjective i.iq i.iq_injective)

theorem primitiveBasis_real (j : Fin s) :
    realQ (primitiveBasis G i j).val = i.re (axis j 1) := by
  unfold primitiveBasis Primitive.K
  rw [Basis.map_apply,Pi.basisFun_apply]
  change realQ (i.iq (Pi.single j 1)) = _
  rw [← i.re_rat,realQ_unit]

include hi

theorem skew_rat : (skewMatrix G χ l₀ i hi).map (fun z => (z:ℚ)) =
    LinearMap.toMatrix (primitiveBasis G i) (primitiveBasis G i).dualBasis
      ((obstructionRat G χ l₀).restrict i.K) := by
  ext a b
  rw [Matrix.map_apply,LinearMap.toMatrix_apply,Basis.dualBasis_repr]
  change _ = obstructionRat G χ l₀ (primitiveBasis G i b).val (primitiveBasis G i a).val
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_intCast,skew_entry,obstructionRat_real,primitiveBasis_real,primitiveBasis_real]

theorem skew_rank : (skewMatrix G χ l₀ i hi).rank =
    Nil.rankOn i.K (obstructionRat G χ l₀) := by
  rw [← Ext.rank_rat,skew_rat,Matrix.rank_eq_finrank_range_toLin _
    (primitiveBasis G i).dualBasis (primitiveBasis G i),Matrix.toLin_toMatrix]
  rfl

theorem neg_skew_rank : (-skewMatrix G χ l₀ i hi).rank =
    Nil.rankOn i.K (obstructionRat G χ l₀) := by
  rw [← skew_transpose,← Ext.rank_rat]
  change ((skewMatrix G χ l₀ i hi).map (fun a => (a:ℚ)))ᵀ.rank = _
  rw [Matrix.rank_transpose,Ext.rank_rat,skew_rank]

theorem skew_pair (n : Z s) (x : Vec s) :
    pairing (skewMatrix G χ l₀ i hi *ᵥ n) x =
      obstruction G χ l₀ (i.re (realZ n)) (i.re x) := by
  let L := (obstruction G χ l₀).comp i.re i.re
  change (∑ a, (↑((skewMatrix G χ l₀ i hi *ᵥ n) a):ℝ)*x a) = L (realZ n) x
  have hs (a) : (↑((skewMatrix G χ l₀ i hi *ᵥ n) a):ℝ) = L (realZ n) (axis a 1) := by
    conv_rhs => rw [← unit_expansion (realZ n)]
    rw [Matrix.mulVec_apply,dotProduct,Int.cast_sum,map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Int.cast_mul,Matrix.row_apply,skew_entry,map_smul,LinearMap.smul_apply,smul_eq_mul,
      mul_comm]
    rfl
  conv_rhs => rw [← unit_expansion x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs,map_smul,smul_eq_mul,mul_comm]

variable (U : Split (M G χ))
  {W : Submodule ℚ (LabelQ G)} {T : Submodule ℝ (Horiz G)}

theorem skew_gauge (hT : Radical G χ W T) (ht : i.re.range ≤ T) (n : Z s) (x : Vec s) :
    pairing (skewMatrix G χ l₀ i hi *ᵥ n) x =
      gaugeForm G χ U l₀ (i.re (realZ n)) (i.re x) -
      gaugeForm G χ U l₀ (i.re x) (i.re (realZ n)) := by
  rw [skew_pair,gaugeForm_skew G χ U hT (ht (LinearMap.mem_range_self _ _))
    (ht (LinearMap.mem_range_self _ _))]

theorem neg_skew_gauge (hT : Radical G χ W T) (ht : i.re.range ≤ T) (n : Z s) (x : Vec s) :
    pairing ((-skewMatrix G χ l₀ i hi) *ᵥ n) x =
      gaugeForm G χ U l₀ (i.re x) (i.re (realZ n)) -
      gaugeForm G χ U l₀ (i.re (realZ n)) (i.re x) := by
  rw [Matrix.neg_mulVec]
  have hn (v : Z s) : pairing (-v) x = -pairing v x := by
    simp [pairing,Finset.sum_neg_distrib]
  rw [hn,skew_gauge G χ l₀ i hi U hT ht,neg_sub]

#print axioms skew_rank
#print axioms neg_skew_rank
#print axioms skew_pair
#print axioms skew_gauge
#print axioms neg_skew_gauge
end Cyclic.Sharp.Vertical
end
