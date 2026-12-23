import OrdersGowersSlicePhase
import SharpGowersTwistCube
import SharpNetworkGCSIntegration

/-! The diagonal real-cover product is an ordinary torus product of
one fewer directions. The convention for row conjugates the latter. -/
noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Sharp MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false
variable {r a k : ℕ} {M : Twist.IMat r} {B : Vec r → Vec r → ℝ}
  {θ : Z r → ℂ} {F : Vertex a → Vec r → ℂ} {f : Vec r → ℂ}

open Sharp.Twist.Reflection (innerMean inner_integrable fill split_first)

lemma project_vertex (h : Fin k → Torus r) (x : Torus r) (w : Vertex k) :
    Ext.torus (Gowers.vertex (fun j => Ext.rep (h j)) (Ext.rep x) w) =
      Gowers.vertex h x w := by
  have ht : Ext.torus (∑ j ∈ w, Ext.rep (h j)) = ∑ j ∈ w, h j := by
    induction w using Finset.induction_on with
    | empty => simp
    | @insert i w hi ih => rw [sum_insert hi,sum_insert hi,Ext.torus_add,Ext.torus_rep,ih]
  rw [Gowers.vertex,Ext.torus_add,Ext.torus_rep,ht,Gowers.vertex]

lemma delta_row (hf : Twist.Conditions M B θ f) (v : Torus r) (x : Vec r) :
    Gowers.delta (Ext.rep v) f x =
      Gowers.e (-B (Ext.rep v) x) * conj (Twist.row B f v (Ext.torus x)) := by
  rw [hf.row_eval,Twist.derivative,map_mul,map_mul,Complex.conj_conj,Gowers.delta]
  have he : Gowers.e (-B (Ext.rep v) x) * conj (Gowers.e (-B (Ext.rep v) x)) = 1 := by
    rw [Complex.mul_conj',Twist.phase_norm,Complex.ofReal_one,one_pow]
  linear_combination -f x * conj (f (x+Ext.rep v)) * he

lemma fill_zero (v : Torus r) (h : Fin k → Torus r) :
    (fun j => Ext.rep (fill 0 v h j)) =
      Fin.cons (α := fun _ : Fin (k+1) => Vec r) (Ext.rep v) (fun i => Ext.rep (h i)) := by
  funext j
  cases j using Fin.cases <;> simp [fill]

lemma diagonal_product (hk : 2 ≤ k) (hf : Twist.Conditions M B θ f)
    (v : Torus r) (h : Fin k → Torus r) (x : Torus r) :
    Gowers.cube (fun _ => f) (fun j => Ext.rep (fill 0 v h j)) (Ext.rep x) =
      conj (Gowers.cube (fun _ => Twist.row B f v) h x) := by
  rw [fill_zero,← Gowers.cube_delta]
  have he := linear_cancel hk (fun y => -B (Ext.rep v) y)
    (fun y z => by rw [hf.add_right,neg_add]) (fun j => Ext.rep (h j)) (Ext.rep x)
  change (∏ w, Gowers.twist w.card
    (Gowers.e (-B (Ext.rep v) (Gowers.vertex (fun j => Ext.rep (h j)) (Ext.rep x) w)))) = 1 at he
  simp only [Gowers.cube,delta_row hf,project_vertex,Gowers.twist_mul,Gowers.twist_conj,
    prod_mul_distrib,map_prod,he,one_mul]

theorem diagonal (hk : 2 ≤ k) (hf : Twist.Conditions M B θ f) :
    mix (k+1) (fun _ => f) =
      ∫ v, conj (Toral.avg (haar r) k (Twist.row B f v)) ∂haar r := by
  have hi := inner_integrable (F := fun _ : Vertex (k+1) => f)
    (fun _ => hf.measurable) (fun _ => hf.bounded)
  refine (split_first 0 _ hi).trans ?_
  simp only [innerMean,diagonal_product hk hf,integral_conj]
  rfl

theorem diagonal_le (hk : 2 ≤ k) (hf : Twist.Conditions M B θ f) :
    ‖mix (k+1) (fun _ => f)‖ ≤
      ∫ v, ‖Toral.avg (haar r) k (Twist.row B f v)‖ ∂haar r := by
  rw [diagonal hk hf,integral_conj,Complex.norm_conj]
  exact norm_integral_le_integral_norm _

#print axioms diagonal
#print axioms diagonal_le

end Cyclic.Orders.Nil.Slice
end
