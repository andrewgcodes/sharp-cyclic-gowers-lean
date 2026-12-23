import OrdersCoordLayerMap
import OrdersShortCentralComm

/-! The logarithmic conjugation map and its displacement. The
latter takes values in the second layer and is rational at a rational
conjugator. Neither assertion requires preserving the original lattice. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Cyclic.Sharp.Vertical Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ} (G : Model d)

open Filter

def CommInto (U T W : Submodule ℚ (VecQ d)) : Prop :=
  ∀ x y, G.log x ∈ realSpace U → G.log y ∈ realSpace T → G.log (G.comm x y) ∈ realSpace W

theorem linearize_mul {J : Model e} {φ : Vec d → Vec e} (hc : Continuous φ)
    (hm : ∀ x y, φ (G.mul x y) = J.mul (φ x) (φ y)) :
    ∃ A : Vec d →ₗ[ℝ] Vec e, ∀ x, A x = J.log (φ (G.exp x)) := by
  have hz : φ 0 = 0 := by
    have he := hm 0 0
    rw [G.mul_zero] at he
    have h := congrArg (J.mul (J.inv (φ 0))) he
    rwa [J.inv_mul,J.inv_mul_cancel,eq_comm] at h
  have hp (x : Vec d) (n : ℕ) : φ (G.pow x n) = J.pow (φ x) n := by
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [G.pow_succ,hm,ih,J.pow_succ]
  let A := fun x => J.log (φ (G.exp x))
  have hA : Continuous A := J.smooth_log.continuous.comp (hc.comp G.smooth_exp.continuous)
  have hs (n : ℕ) (x : Vec d) : A ((n:ℝ) • x) = (n:ℝ) • A x := by
    simp only [A,G.exp_nat,hp,J.log_pow]
  have hi (n : ℕ) (x : Vec d) : A ((n:ℝ)⁻¹ • x) = (n:ℝ)⁻¹ • A x := by
    by_cases hn : (n:ℝ) = 0
    · simp [hn,A,hz]
    rw [← smul_right_inj hn,← hs,smul_inv_smul₀ hn,smul_inv_smul₀ hn]
  have hxy (x y : Vec d) : A (G.logMul x y) = J.logMul (A x) (A y) := by
    simp only [A,logMul,exp_log,hm]
  have ha (x y : Vec d) : A (x+y) = A x + A y := by
    have he (n : ℕ) :
        A ((n:ℝ) • G.contracted x y (n:ℝ)⁻¹) =
        (n:ℝ) • J.contracted (A x) (A y) (n:ℝ)⁻¹ := by
      change A ((n:ℝ) • G.logMul ((n:ℝ)⁻¹ • x) ((n:ℝ)⁻¹ • y)) = _
      rw [hs,hxy,hi,hi]
      rfl
    have ht := (hA.tendsto (x+y)).comp (G.contracted_limit x y)
    simp only [Function.comp_def,he] at ht
    exact tendsto_nhds_unique ht (J.contracted_limit _ _)
  exact ⟨((AddMonoidHom.mk' A ha).toRealLinearMap hA).toLinearMap,fun _ => rfl⟩

private theorem adjoint_exists (u : Vec d) :
    ∃ A : Vec d →ₗ[ℝ] Vec d, ∀ y, A y = G.log (G.mul (G.mul u (G.exp y)) (G.inv u)) := by
  refine G.linearize_mul (J := G) (φ := fun x => G.mul (G.mul u x) (G.inv u)) ?_ ?_
  · exact G.continuous_mul.comp
      ((G.continuous_mul.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  intro x y
  simp only [G.assoc,G.inv_mul_cancel]

def adj (u : Vec d) : Vec d →ₗ[ℝ] Vec d := (G.adjoint_exists u).choose
def adjDiff (u : Vec d) : Vec d →ₗ[ℝ] Vec d := G.adj u - LinearMap.id

lemma adj_apply (u y : Vec d) :
    G.adj u y = G.log (G.mul (G.mul u (G.exp y)) (G.inv u)) :=
  (G.adjoint_exists u).choose_spec y

lemma adjDiff_apply (u y : Vec d) :
    G.adjDiff u y = G.log (G.mul (G.mul u (G.exp y)) (G.inv u)) - y := by
  rw [adjDiff,LinearMap.sub_apply,LinearMap.id_apply,adj_apply]

lemma adjDiff_rat {u y : Vec d} (hu : rationalPoint u) (hy : rationalPoint y) :
    rationalPoint (G.adjDiff u y) := by
  have hi : rationalPoint (G.inv u) := by
    have h := (rationalPoint_of_integral (integral_zero (d := d))).sub (G.log_rat hu)
    rw [zero_sub] at h
    simpa only [G.exp_neg,G.exp_log] using G.exp_rat h
  rw [G.adjDiff_apply]
  exact (G.log_rat (G.mul_rat (G.mul_rat hu (G.exp_rat hy)) hi)).sub hy

lemma adjDiff_comm {W : Submodule ℚ (VecQ d)} (hW : G.ideal W) (x y : Vec d) :
    G.adjDiff x (G.log y) ∈ realSpace W ↔ G.log (G.comm x y) ∈ realSpace W := by
  let K := hW.subgroup
  let _ : K.Normal := hW.normal
  rw [G.adjDiff_apply,G.exp_log,← G.logCoset_eq_iff K hW.mem_subgroup,
    ← G.logCoset_one K hW.mem_subgroup]
  have he (z : Vec d) : G.logCoset K (G.log z) = QuotientGroup.mk' K (G.ofVec z) := by
    rw [logCoset,exp_log]
    rfl
  rw [he,he,he,comm,inv_prod,← G.assoc]
  let a := G.ofVec (G.mul (G.mul x y) (G.inv x))
  let b := G.ofVec y
  change (QuotientGroup.mk' K) a = (QuotientGroup.mk' K) b ↔
    (QuotientGroup.mk' K) (a * b⁻¹) = 1
  rw [map_mul,map_inv,mul_inv_eq_one]

lemma adjDiff_second (u y : Vec d) : G.level 2 (G.adjDiff u y) := by
  rw [← G.mem_layerQ]
  have hh := G.adjDiff_comm (G.layerQ_ideal 2) u (G.exp y)
  rw [G.log_exp,G.log_mem_layerQ] at hh
  exact hh.mpr (G.level_comm (G.level_one _) (G.level_one _))

lemma comm_log_swap {W : Submodule ℚ (VecQ d)} (x y : Vec d) :
    G.log (G.comm x y) ∈ realSpace W ↔ G.log (G.comm y x) ∈ realSpace W := by
  have he : G.comm x y = G.inv (G.comm y x) := by
    simp only [comm,inv_prod,inv_inv]
  rw [he,G.log_inv,Submodule.neg_mem_iff]

#print axioms linearize_mul
#print axioms adjDiff_comm
#print axioms adjDiff_second
end Cyclic.Orders.Nil.Model
