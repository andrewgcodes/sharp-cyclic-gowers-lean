import OrdersControlReweightChart
import OrdersControlNewton
import OrdersBalanceProduct
import OrdersLayersLie

/-!
# Polynomial samples form a Lie subalgebra

Put one copy of the original model at each of finitely many times.
In the adapted basis consider the tuples whose coordinates can each
be interpolated at their assigned degree. Bilinearity and the bracket
filtration make this a real Lie subalgebra of the product.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Reweight
open Sharp.Vertical Finset
set_option autoImplicit false
variable {d s : ℕ} {P : ℕ → Submodule ℚ (VecQ d)}

namespace Samples
open Interleaved
variable (G : Model d) {l : ℕ}

abbrev D (d l : ℕ) := Interleaved.dim (fun _ : Fin l => d)
abbrev group (l : ℕ) := model (fun _ : Fin l => G)

def atNode (i : Fin l) : Vec (D d l) →ₗ[ℝ] Vec d where
  toFun x := read (fun _ : Fin l => G) x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma at_logMul (i : Fin l) (x y : Vec (D d l)) :
    atNode G i ((group G l).logMul x y) = G.logMul (atNode G i x) (atNode G i y) := by
  let π := projection (fun _ : Fin l => G) i
  let f := (atNode G i).toContinuousLinearMap
  have hf : Continuous π.toFun := f.continuous
  have he : extendQ (π.logQ hf) = atNode G i := by
    rw [Model.Hom.extend_logQ]
    change (fderiv ℝ f 0).toLinearMap = _
    rw [ContinuousLinearMap.fderiv]
    rfl
  rw [← he]
  exact π.logQ_logMul hf x y

lemma at_bracket (i : Fin l) (x y : Vec (D d l)) :
    atNode G i (extendC (group G l).bracketQ x y) =
      extendC G.bracketQ (atNode G i x) (atNode G i y) :=
  Model.map_extendC _ (at_logMul G i) x y

def sample (B : Chart P s) (l : ℕ) (x : Vec d) : Vec (D d l) :=
  Interleaved.pack (fun _ : Fin l => G) fun j =>
    B.fromBasis (fun i => (j.val:ℝ)^(B.w i) * x i)

lemma at_sample (B : Chart P s) (x : Vec d) (i : Fin l) :
    atNode G i (sample G B l x) = B.fromBasis (fun j => (i.val:ℝ)^(B.w j) * x j) :=
  read_pack (fun _ : Fin l => G) (fun j => B.fromBasis (fun k => (j.val:ℝ)^(B.w k) * x k)) i

end Samples

namespace Chart
variable (B : Chart P s) (G : Model d)

def Graded : Prop :=
  ∀ i j, ∀ x ∈ P i, ∀ y ∈ P j, G.bracketQ x y ∈ P (i+j)

def bracket (x y : Vec d) :=
  B.toBasis (extendC G.bracketQ (B.fromBasis x) (B.fromBasis y))

lemma bracket_zero (h : Graded (P := P) G) (i j k : Fin d)
    (hk : B.w k < B.w i + B.w j) : B.bracket G (axis i 1) (axis j 1) k = 0 := by
  rw [bracket,B.from_col,B.from_col,extendC_apply]
  exact B.row_zero (realSpace_mem (h _ _ _ (B.col i) _ (B.col j))) k hk

lemma bracket_sum (x y : Vec d) (k : Fin d) :
    B.bracket G x y k = ∑ i, ∑ j, x i * y j * B.bracket G (axis i 1) (axis j 1) k := by
  unfold bracket
  rw [B.from_sum x,B.from_sum y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma bracket_degree (h : Graded (P := P) G) {a b : ℝ → Vec d}
    (ha : ∀ i, Period.uni.deg (B.w i) (fun t => a t i))
    (hb : ∀ i, Period.uni.deg (B.w i) (fun t => b t i)) (k : Fin d) :
    Period.uni.deg (B.w k) (fun t => B.bracket G (a t) (b t) k) := by
  simp only [B.bracket_sum G (a _) (b _)]
  apply Period.uni.sum (f := fun i t => ∑ j, a t i * b t j * B.bracket G (axis i 1) (axis j 1) k)
  intro i _
  apply Period.uni.sum (f := fun j t => a t i * b t j * B.bracket G (axis i 1) (axis j 1) k)
  intro j _
  by_cases hk : B.w k < B.w i+B.w j
  · simp only [B.bracket_zero G h i j k hk,mul_zero]
    exact Period.uni.const _
  simpa only [mul_comm (B.bracket G (axis i 1) (axis j 1) k)] using
    Period.uni.scale (B.bracket G (axis i 1) (axis j 1) k)
      (Period.uni.mono (le_of_not_gt hk) (Period.uni.mul (ha i) (hb j)))

end Chart
#print axioms Samples.at_bracket
#print axioms Chart.bracket_degree
end Cyclic.Orders.Nil.Reweight
