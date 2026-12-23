import OrdersArrayLiftWordMap

/-! For every integer point of the sample box, the
same two distance bounds apply. Neither estimate contains
the cardinality of that box. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {e : ℕ} {G : Model d} {H : Model e} {K : ℝ}


variable (G : Model d) (m : ℕ) (h : Closed G m) {z : Sample m}

theorem evaluation_axis (hz : Nil.integral z) (hk : 1 ≤ K)
    (hb : ∀ a, |z a| ≤ K) : AxisBound (projection G m h hz) (K^G.step) := by
  rintro _ ⟨i,t,rfl⟩
  change Model.isAxis (projectAt G m h z (Nil.axis i t)) ∧
    ‖projectAt G m h z (Nil.axis i t)‖ ≤ K^G.step * ‖Nil.axis i t‖
  rw [project_axis,Nil.norm_axis,Nil.norm_axis,abs_mul,mul_comm (K^G.step)]
  exact ⟨⟨_,_,rfl⟩,mul_le_mul_of_nonneg_left (factor_bound G m hk hb i) (abs_nonneg _)⟩

theorem evaluation_word (hz : Nil.integral z) (hk : 1 ≤ K) (hb : ∀ a, |z a| ≤ K)
    (x y : Vec (dim G m)) :
    G.wordDist (projectAt G m h z x) (projectAt G m h z y) ≤
      K^G.step * (raw G m h).model.wordDist x y :=
  (evaluation_axis G m h hz hk hb).word (pow_nonneg (zero_le_one.trans hk) _) x y

theorem evaluation_dist (hz : Nil.integral z) (hk : 1 ≤ K) (hb : ∀ a, |z a| ≤ K)
    (x y : Vec (dim G m)) :
    G.dist (projectAt G m h z x) (projectAt G m h z y) ≤
      K^G.step * (dim G m * (raw G m h).model.dist x y) :=
  (evaluation_axis G m h hz hk hb).dist (pow_nonneg (zero_le_one.trans hk) _) x y

#print axioms evaluation_axis
#print axioms evaluation_word
#print axioms evaluation_dist

end Cyclic.Orders.Joint.ArrayLift
end
