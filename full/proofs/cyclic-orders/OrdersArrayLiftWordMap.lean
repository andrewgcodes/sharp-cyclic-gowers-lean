import OrdersArrayLiftHom
import OrdersCoordChain

/-! A homomorphism with uniformly controlled elementary
axes transports a word in either orientation. Taking the
infimum after the lattice correction retains the same bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {e : ℕ} {G : Model d} {H : Model e} {K : ℝ}


def AxisBound (π : G.Hom H) (K : ℝ) :=
  ∀ b, Model.isAxis b → Model.isAxis (π.toFun b) ∧ ‖π.toFun b‖ ≤ K*‖b‖

variable {π : G.Hom H}

theorem AxisBound.chain (h : AxisBound π K) {x y : Vec d} {r : ℝ}
    (hr : G.Chain Model.isAxis x y r) :
    ∃ t ≤ K*r, H.Chain Model.isAxis (π.toFun x) (π.toFun y) t := by
  induction hr with
  | refl => exact ⟨0,by simp,.refl _⟩
  | @step y r _ b hb ih =>
    obtain ⟨t,ht,hw⟩ := ih
    rw [π.mul,mul_add]
    exact ⟨_,add_le_add ht (h b hb).2,hw.step (h b hb).1⟩
  | @back y r _ b hb ih =>
    obtain ⟨t,ht,hw⟩ := ih
    rw [π.mul,π.inv,mul_add]
    exact ⟨_,add_le_add ht (h b hb).2,hw.back (h b hb).1⟩

theorem AxisBound.word (h : AxisBound π K) (hk : 0 ≤ K) (x y : Vec d) :
    H.wordDist (π.toFun x) (π.toFun y) ≤ K*G.wordDist x y := by
  apply Nil.le_mul_inf (G.word_costs_nonempty x y) hk
  rintro r ⟨z,hr,he⟩
  obtain ⟨t,ht,hw⟩ := h.chain hr
  exact (csInf_le (H.costs_bddBelow Model.isAxis _ _) ⟨_,hw,π.equiv he⟩).trans ht

theorem AxisBound.dist (h : AxisBound π K) (hk : 0 ≤ K) (x y : Vec d) :
    H.dist (π.toFun x) (π.toFun y) ≤ K * (d * G.dist x y) :=
  (H.compare_word _ _).1.trans ((h.word hk x y).trans
    (mul_le_mul_of_nonneg_left (G.compare_word x y).2 hk))

#print axioms AxisBound.chain
#print axioms AxisBound.word
#print axioms AxisBound.dist

end Cyclic.Orders.Joint.ArrayLift
end
