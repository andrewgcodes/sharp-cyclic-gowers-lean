import OrdersArrayLiftPrefix

/-! A second induction on the remaining weight gives
a polynomial bound for transporting a word generator
through an arbitrary vector with bounded coordinates. -/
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


theorem prefix_bound (hs : SignedAxes G) (hb : ∀ a, |b a| ≤ R)
    (hR : 0 ≤ R) (k : ℕ) : PrefixBound G b R k := by
  induction k with
  | zero =>
    intro n hn a ha
    have := G.degree a
    omega
  | succ k ih =>
    intro n hn a ha t x
    exact (prefix_linear hs hb hR ih a ha t n hn x).mono
      (mul_le_mul_of_nonneg_right (prefix_factor hR hn k) (abs_nonneg t))

theorem left_generator (hs : SignedAxes G) (hb : ∀ a, |b a| ≤ R)
    (hR : 0 ≤ R) (a : Fin d) (t : ℝ) (x : Vec d) :
    Within G (G.mul b x) (G.mul b (G.mul (axis a t) x)) ((1+d*R)^G.step * |t|) := by
  have hp := G.positive a
  simpa only [Nil.cut_full] using prefix_bound hs hb hR G.step d le_rfl a (by omega) t x

theorem left_step (hs : SignedAxes G) (hb : ∀ a, |b a| ≤ R)
    (hR : 0 ≤ R) {v : Vec d} (hv : Model.isAxis v) (x : Vec d) :
    Within G (G.mul b x) (G.mul b (G.mul v x)) ((1+d*R)^G.step * ‖v‖) := by
  obtain ⟨a,t,rfl⟩ := hv
  rw [Nil.norm_axis]
  exact left_generator hs hb hR a t x

#print axioms prefix_bound
#print axioms left_generator
#print axioms left_step

end Cyclic.Orders.Joint.ArrayLift
end
