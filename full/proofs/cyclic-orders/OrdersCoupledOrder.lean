import OrdersCoupledAdd

/-! One positive integer of size at most the square of
the local denominator bound works for the entire set, including
all its torsion components. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}
variable {d : ℕ} {w : G → Vec m × Vec r} {x : G} {v : Vec m × Vec r}


theorem uniform (h₀ : 0 ∈ S) (hK : 1 ≤ K) (hH : 0 ≤ H)
    (h : ∀ x ∈ sums K S, Represents π u K H x) :
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ K^2 ∧ ∀ x ∈ S, ∃ z : Z m,
      ‖realZ z‖ ≤ D*K + ((m:ℝ)+r)*↑(3*K^4:ℕ) ∧
      Close π (D*H + ((m:ℝ)+r)*(3*K^3*H)) (D • x - read u z) := by
  choose! v hv using fun x hx => (h x hx).lift
  let f := cls π u (3*K^4) (3*K^3*H) v
  have ho (x) (hx : x ∈ sums K S) : ∃ d : ℕ, 1 ≤ d ∧ d ≤ K ∧ d • f x = 0 := by
    obtain ⟨d,hd,hk,z,y,hx',hz⟩ := (hv x hx).2.2
    exact ⟨d,hd,hk,kill hx' hz⟩
  obtain ⟨D,hD,hd,hf⟩ := Short.uniform_order h₀ hK f ho
    (fun x hx y hy hz => additive (hv x hx) (hv y hy) (hv _ hz))
  refine ⟨D,hD,hd,fun x hx => ?_⟩
  have hw := hv x (sums_single h₀ hK hx)
  exact recover (hf x hx) hw.1 hw.2.1 (by positivity)

#print axioms uniform

end Cyclic.Orders.Joint.Coupled
end
