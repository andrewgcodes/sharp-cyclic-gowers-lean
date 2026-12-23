import OrdersControlExactFourEstimate
import OrdersUnitsNearFourForm

/-! Separate the integral and fractional parts of every coefficient.
Only the fractional parts enter the distance estimate. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
open Gate.Compiler (Z)
open Row
open scoped Matrix
variable {r : ℕ} {Y : Type}

variable {R : ℝ} {u v : Vec r}

lemma triple_gap (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) (i j k : Fin r) :
    |u i*u j*u k-v i*v j*v k| ≤ 3*R^2*‖u-v‖ := by
  have hr := (norm_nonneg _).trans hu
  have hp := pair_gap hv hu le_rfl i j
  have ht : |v i*v j| ≤ R^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul ((Coord.abs_coord_le v i).trans hv) ((Coord.abs_coord_le v j).trans hv)
      (abs_nonneg _) hr
  rw [show u i*u j*u k-v i*v j*v k = (u i*u j-v i*v j)*u k+v i*v j*(u k-v k) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hp ((Coord.abs_coord_le u k).trans hu) (abs_nonneg _) (by positivity))
    (mul_le_mul ht (Coord.abs_coord_le (u-v) k) (abs_nonneg _) (by positivity))).trans_eq
      (by ring)

variable [Fintype Y] [DecidableEq Y] {S : Shape r Y}

theorem round_list {I : Type} [Fintype I] (hR : 16 ≤ R)
    (hi : (Fintype.card I : ℝ) ≤ R^3) (a : I → ℝ) (U : I → Op r Y)
    (ha : ∀ i, Action S (U i))
    (hl : ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R → ∀ i,
      |U i u (Pi.single base 1) - U i v (Pi.single base 1)| ≤ 3*R^2*‖u-v‖)
    (F : Vec r → ℝ) (hf : ∀ u, F u = ∑ i, a i * U i u (Pi.single base 1)) :
    ∃ f : Op r Y, ∃ h : Action S f, h.Error R F := by
  let b := fun i => (⌊a i⌋ : ℝ)
  have hz (i) : Z (b i) := ⟨_,rfl⟩
  have he (i) : |a i - b i| ≤ 1 := by
    change |Int.fract (a i)| ≤ 1
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  let V := fun i u v => b i * U i u v
  have h : Action S (fun u v => ∑ i, V i u v) := Action.sum (U := V) fun i =>
    (ha i).times (hz i)
  refine ⟨_,h,?_⟩
  intro u v hu hv
  rw [h.last_entry,h.last_entry,hf,hf,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  have ht (i : I) : |(a i * U i u (Pi.single base 1) - V i u (Pi.single base 1)) -
      (a i * U i v (Pi.single base 1) - V i v (Pi.single base 1))| ≤ 3*R^2*‖u-v‖ := by
    unfold V
    rw [← sub_mul,← sub_mul,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (he i)).trans (hl u v hu hv i)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun i _ => ht i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 3*R^2*‖u-v‖)).trans ?_
  rw [show R^3*(3*R^2*‖u-v‖) = 3*R^5*‖u-v‖ by ring,pow_succ' R 5]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : (3:ℝ) ≤ R) (by positivity)) (norm_nonneg _)

theorem quadratic (hR : 16 ≤ R) (hr : (r:ℝ) ≤ R)
    (T : Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] ℝ) :
    ∃ f : Op r Empty, ∃ h : Action (quadShape r) f, h.Error R (fun u => T u u) := by
  let a := fun i : Fin r × Fin r => T (Pi.single i.1 1) (Pi.single i.2 1)
  refine round_list hR ?_ a (fun i => pairOp i.1 i.2) (fun i => pair_action _ _) ?_ _ ?_
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [← sq]
    exact (pow_le_pow_left₀ (by positivity) hr 2).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 2 ≤ 3))
  · intro u v hu hv i
    rw [pair_val,pair_val]
    exact (pair_gap hv hu le_rfl _ _).trans (mul_le_mul_of_nonneg_right
      (by nlinarith) (norm_nonneg _))
  intro u
  simp only [Fintype.sum_prod_type,a,pair_val]
  exact Gate.Compiler.Form.bilinear_eval _ _ _

theorem cubic (hR : 16 ≤ R) (hr : (r:ℝ) ≤ R)
    (T : Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] Vec r →ₗ[ℝ] ℝ) :
    ∃ f : Op r (Fin r × Fin r), ∃ h : Action (cubicShape r) f,
      h.Error R (fun u => T u u u) := by
  let a := fun i : Fin r × Fin r × Fin r =>
    T (Pi.single i.1 1) (Pi.single i.2.1 1) (Pi.single i.2.2 1)
  refine round_list hR ?_ a (fun i => tripleOp i.1 i.2.1 i.2.2) (fun i => triple_action _ _ _)
    ?_ _ ?_
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [show (r:ℝ)*(r*r) = r^3 by ring]
    exact pow_le_pow_left₀ (by positivity) hr _
  · intro u v hu hv i
    rw [triple_val,triple_val]
    exact triple_gap hu hv _ _ _
  intro u
  simp only [Fintype.sum_prod_type,a,triple_val]
  conv_lhs => lhs; lhs; rhs; rw [← Gate.Compiler.Form.expand u]
  rw [map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,
    Gate.Compiler.Form.bilinear_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

#print axioms quadratic
#print axioms cubic
end Primitive
end Cyclic.Orders.NearFour.Exact
end
