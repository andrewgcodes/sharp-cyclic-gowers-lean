import OrdersCrossingCombined
import OrdersUnitsFlagBlur

/-! Control the harmonic at the exact rescaled arguments.
A power on the disk costs at most its exponent. No estimate
on a representative of the inverse field element is used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
variable {d n : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}
open Cyclic.Orders.Flag.Removal (masked)
variable {I : Type} {j : ℕ} {δ : ℝ}


lemma disk_power {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x-y‖ ≤ δ)
    (j : ℕ) : ‖x^j-y^j‖ ≤ j*δ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hm : ‖y^j‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hy
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (product_change hx h).trans
      (add_le_add ih (mul_le_of_le_one_left ((norm_nonneg _).trans h) hm))

lemma powered_pair_bound {U : ZMod p → ℂ} (hu : Bdd U) (a b : ZMod p) (j : ℕ) :
    ‖paired (powered j U) a b‖ ≤ 1 := by
  rw [paired,norm_mul,Complex.norm_conj,powered,powered,norm_pow,norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hu _)) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (hu _))

lemma powered_pair_change {U W : ZMod p → ℂ} (hu : Bdd U) (hw : Bdd W)
    {a a' b : ZMod p}
    (ha : ‖U ((j:ZMod p)⁻¹*a)-W ((j:ZMod p)⁻¹*a')‖ ≤ δ)
    (hb : ‖U ((j:ZMod p)⁻¹*b)-W ((j:ZMod p)⁻¹*b)‖ ≤ δ) :
    ‖paired (powered j U) a b - paired (powered j W) a' b‖ ≤ j*δ + j*δ := by
  rw [paired,paired,mul_comm (conj _),mul_comm (conj (powered j W a'))]
  refine paired_change ?_ ?_ (disk_power (hu _) (hw _) hb j) (disk_power (hu _) (hw _) ha j)
  · rw [powered,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hu _)
  · rw [powered,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hw _)

lemma twist_change (l : ℕ) (x y : ℂ) : ‖twist l x - twist l y‖ = ‖x-y‖ := by
  unfold twist
  split
  · rfl
  rw [← map_sub,Complex.norm_conj]

#print axioms disk_power
#print axioms powered_pair_bound
#print axioms powered_pair_change
#print axioms twist_change

end Cyclic.Orders.Joint.Crossing
end
