import OrdersArrayLiftLeftWord

/-! One site is read by evaluation followed by left
translation. The word estimate keeps the generator cost
and the chain estimate pays the source dimension once. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Nil (axis cut)
variable {G : Model d} {b : Vec d} {R : ℝ}


def readSite (G : Model d) (m : ℕ) (h : Closed G m) (b : Vec d)
    (z : Sample m) (v : Vec (dim G m)) :=
  G.mul b (projectAt G m h z v)

variable {z : Sample m} {K : ℝ}

theorem site_word (h : Closed G m) (hs : SignedAxes G)
    (hb : ∀ a, |b a| ≤ R) (hR : 0 ≤ R) (hz : Nil.integral z)
    (hk : 1 ≤ K) (hbz : ∀ a, |z a| ≤ K) (x y : Vec (dim G m)) :
    G.wordDist (readSite G m h b z x) (readSite G m h b z y) ≤
      ((1+d*R)^G.step * K^G.step) * (raw G m h).model.wordDist x y := by
  rw [mul_assoc]
  exact (left_word hs hb hR _ _).trans
    (mul_le_mul_of_nonneg_left (evaluation_word G m h hz hk hbz x y) (by positivity))

theorem site_dist (h : Closed G m) (hs : SignedAxes G)
    (hb : ∀ a, |b a| ≤ R) (hR : 0 ≤ R) (hz : Nil.integral z)
    (hk : 1 ≤ K) (hbz : ∀ a, |z a| ≤ K) (x y : Vec (dim G m)) :
    G.dist (readSite G m h b z x) (readSite G m h b z y) ≤
      ((1+d*R)^G.step * K^G.step) * (dim G m * (raw G m h).model.dist x y) :=
  (G.compare_word _ _).1.trans ((site_word h hs hb hR hz hk hbz x y).trans
    (mul_le_mul_of_nonneg_left ((raw G m h).model.compare_word x y).2 (by positivity)))

#print axioms site_word
#print axioms site_dist

end Cyclic.Orders.Joint.ArrayLift
end
