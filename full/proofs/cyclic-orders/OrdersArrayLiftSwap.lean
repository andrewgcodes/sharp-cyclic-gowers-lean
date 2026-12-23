import OrdersArrayLiftDisplacement

/-! The cost of transporting one letter across the next
factor of a prefix increases only by the cost of the
commutator transported across the shorter prefix. -/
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


def PrefixBound (G : Model d) (b : Vec d) (R : ℝ) (k : ℕ) : Prop :=
  ∀ n ≤ d, ∀ a : Fin d, G.step < G.w a + k → ∀ (t : ℝ) (x : Vec d),
    Within G (G.mul (cut b n) x) (G.mul (cut b n) (G.mul (axis a t) x))
      ((1 + d * R)^k * |t|)

lemma swap_identity (G : Model d) (x y z : Vec d) :
    G.mul x (G.mul y z) = G.mul (G.comm x y) (G.mul y (G.mul x z)) := by
  rw [← G.assoc y x z,← G.assoc (G.comm x y),Model.comm,G.inv_mul_cancel_right,G.assoc]

lemma swap_increment (hs : SignedAxes G) (hb : ∀ a, |b a| ≤ R)
    (hR : 0 ≤ R) (ih : PrefixBound G b R k) (a c : Fin d)
    (hc : G.step < G.w c + (k+1)) (t : ℝ) (x : Vec d) :
    Within G (G.mul (cut b a.val) (G.mul (axis c t) (G.mul (axis a (b a)) x)))
      (G.mul (cut b a.val) (G.mul (axis a (b a)) (G.mul (axis c t) x)))
      ((1+d*R)^k * (R*|t|)) := by
  rw [swap_identity G (axis a (b a)) (axis c t) x]
  rcases signed_change hs a c (b a) t with hz|⟨e,u,hew,hu,he⟩
  · rw [hz,G.zero_mul]
    exact Within.refl _ (by positivity)
  rw [he]
  apply (ih _ a.isLt.le e (by omega) u _).mono
  rw [hu]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb a) (abs_nonneg t))
    (by positivity)

#print axioms swap_identity
#print axioms swap_increment

end Cyclic.Orders.Joint.ArrayLift
end
