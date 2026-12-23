import OrdersCrossingShared
import OrdersArityReadout

/-! Apply the common orbit at the numerical choices
made by the sweep. Only the sensitivity exponent of the
sweep is added to the metric bound. -/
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
variable {A C : ℕ} {I : Type} {V : I → X p (d+1) → ZMod p → ℂ}


def OnCorners (d A C n : ℕ) (V : I → X p (d+1) → ZMod p → ℂ) :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2^(A*n+3) → ∀ b c (s : History p), s.length = d+1 →
    Shared (fun v i => cornerList V j b c i v) s
      (initialRate d A*n) (width d A n) (C*n^(d+1)) (C*n)

theorem PublicTest.readout {j : ℕ} {b : ZMod p} {c : X p (d+1)}
    (ht : PublicTest d A n F V j b c) (hn : 1 ≤ n)
    (hj : 1 ≤ j) (hj' : j ≤ 2^(A*n+3)) (hV : OnCorners d A C n V) :
    Readout d (publicRate d A+C) n F := by
  obtain ⟨s,hlen,g,hg,hscore,hread⟩ := public_bounds hn ht
  have ho := (hV j hj hj' b c s hlen).conjugate (b:=publicRate d A*n) hg hread
  refine ⟨fun v => conj (g v),⟨ho.1,?_⟩,?_⟩
  · intro a z
    exact Block.mono (k:=d+2) (D:=C*n^(d+1)) (n:=publicRate d A*n+C*n)
      (g:=fun x => conj (g (fun i => a i + (commonSlope (d+2)*x+z)))) (ho.2 a z)
      (Nat.mul_le_mul_right _ (Nat.le_add_left C _)) (by rw [add_mul])
  · exact (eps_le (Nat.mul_le_mul_right n (Nat.le_add_right (publicRate d A) C))).trans
      (hscore.trans (Complex.re_le_norm _))

#print axioms PublicTest.readout

end Cyclic.Orders.Joint.Crossing
end
