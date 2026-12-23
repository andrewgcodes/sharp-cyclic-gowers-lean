import OrdersCoordLogGroup

/-! A normal subgroup which is a vector space in logarithmic
coordinates. Products of small roots prove one direction of the
coset criterion. Polynomial continuation of integral powers proves
the reverse implication, with no divisibility assumption on a quotient. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset Filter
open scoped Topology
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

private lemma real_line_degree (x : Vec d) (i : Fin d) :
    realCurve.deg (G.w i) (fun t : ℝ => (t • x) i) := by
  simp only [Pi.smul_apply,smul_eq_mul]
  simpa only [id_eq,mul_comm (x i)] using
    realCurve.mono (G.positive i) (realCurve.scale (x i) realCurve_id)

lemma contracted_degree (x y : Vec d) (i : Fin d) :
    realCurve.deg (G.w i) (fun t => G.contracted x y t i) :=
  (G.logMul_word i).grading realCurve (x := fun t : ℝ => t • x) (y := fun t : ℝ => t • y)
    (G.real_line_degree x) (G.real_line_degree y)

theorem curve_in_subspace {W : Submodule ℝ (Vec d)} {f : ℝ → Vec d}
    (hf : ∀ i, realCurve.deg (G.w i) (fun t => f t i))
    (h : ∀ n : ℕ, f n ∈ W) (t : ℝ) : f t ∈ W := by
  let S := range (G.step+1)
  let u := (Nat.cast : ℕ → ℝ)
  have he : f t = ∑ n ∈ S, (Lagrange.basis S u n).eval t • f n := by
    funext i
    obtain ⟨q,hq,hv⟩ := hf i
    have hd : q.degree < (S.card : WithBot ℕ) := by
      apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      apply WithBot.coe_lt_coe.mpr
      exact (hq.trans (G.degree i)).trans_lt (by simp [S])
    dsimp only at hv
    have eq := Lagrange.eq_interpolate (v := u) Nat.cast_injective.injOn hd
    conv_lhs => rw [hv,eq,Lagrange.interpolate_apply,Polynomial.eval_finsetSum]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Polynomial.eval_mul,Polynomial.eval_C]
    exact sum_congr rfl (fun n _ => by rw [hv]; exact mul_comm _ _)
  rw [he]
  exact W.sum_mem fun n _ => W.smul_mem _ (h n)

variable (K : Subgroup G.Point)

/-- Quotient projection in first-kind coordinates. -/
def logCoset (x : Vec d) : G.Point ⧸ K := QuotientGroup.mk (G.ofVec (G.exp x))

lemma logCoset_continuous : Continuous (G.logCoset K) :=
  (QuotientGroup.continuous_mk (N := K)).comp
    ((show Continuous G.ofVec from continuous_id).comp G.smooth_exp.continuous)

variable [K.Normal]

lemma logCoset_mul (x y : Vec d) :
    G.logCoset K (G.logMul x y) = G.logCoset K x * G.logCoset K y := by
  rw [logCoset,exp_logMul]
  exact map_mul (QuotientGroup.mk' K) (G.ofVec (G.exp x)) (G.ofVec (G.exp y))

lemma logCoset_neg (x : Vec d) : G.logCoset K (-x) = (G.logCoset K x)⁻¹ := by
  rw [logCoset,exp_neg]
  exact map_inv (QuotientGroup.mk' K) (G.ofVec (G.exp x))

lemma logCoset_nat (x : Vec d) (n : ℕ) :
    G.logCoset K ((n:ℝ) • x) = (G.logCoset K x)^n := by
  rw [logCoset,exp_nat,ofVec_pow]
  exact map_pow (QuotientGroup.mk' K) _ _

variable {U : Submodule ℝ (Vec d)}
  (hK : ∀ x, G.ofVec x ∈ K ↔ G.log x ∈ U)
include hK

lemma logCoset_one (x : Vec d) : G.logCoset K x = 1 ↔ x ∈ U := by
  rw [logCoset,QuotientGroup.eq_one_iff,hK,G.log_exp]

lemma logCoset_eq_of_sub {x y : Vec d} (hxy : x-y ∈ U) :
    G.logCoset K x = G.logCoset K y := by
  let : IsClosed (K : Set G.Point) := by
    change IsClosed {x : Vec d | G.ofVec x ∈ K}
    simpa only [hK] using
      (show IsClosed {x : Vec d | G.log x ∈ U} from
        U.closed_of_finiteDimensional.preimage G.smooth_log.continuous)
  have ht := ((G.logCoset_continuous K).tendsto _).comp (G.contracted_limit y (x-y))
  rw [add_sub_cancel] at ht
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change G.logCoset K y =
    G.logCoset K ((n:ℝ) • G.logMul ((n:ℝ)⁻¹ • y) ((n:ℝ)⁻¹ • (x-y)))
  rw [G.logCoset_nat,G.logCoset_mul,(G.logCoset_one K hK _).mpr (U.smul_mem _ hxy),
    _root_.mul_one,← G.logCoset_nat,smul_inv_smul₀ h0]

lemma sub_of_logCoset_eq {x y : Vec d} (hxy : G.logCoset K x = G.logCoset K y) :
    x-y ∈ U := by
  have h (n : ℕ) : G.contracted (-y) x n ∈ U := by
    rw [← G.logCoset_one K hK]
    change G.logCoset K (G.logMul ((n:ℝ) • -y) ((n:ℝ) • x)) = 1
    rw [G.logCoset_mul,smul_neg,G.logCoset_neg,G.logCoset_nat,G.logCoset_nat,
      hxy,_root_.inv_mul_cancel]
  rw [sub_eq_neg_add]
  exact U.closed_of_finiteDimensional.mem_of_tendsto (G.contracted_limit (-y) x)
    (Eventually.of_forall fun n => U.smul_mem _ (G.curve_in_subspace
      (G.contracted_degree (-y) x) h (n:ℝ)⁻¹))

theorem logCoset_eq_iff (x y : Vec d) :
    G.logCoset K x = G.logCoset K y ↔ x-y ∈ U :=
  ⟨G.sub_of_logCoset_eq K hK,G.logCoset_eq_of_sub K hK⟩

#print axioms curve_in_subspace
#print axioms logCoset_eq_iff
end Cyclic.Orders.Nil.Model
