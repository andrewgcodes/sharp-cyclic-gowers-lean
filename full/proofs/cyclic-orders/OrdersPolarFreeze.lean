import OrdersPolarMean
import OrdersFibreExactFour

/-! Average both auxiliary translates before choosing
the common sample of masked cubes. This keeps the original
function in the fourth moment. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
open Cyclic.Orders.Flag.Weights
open NearFour.Exact (Kernel)
variable [Fact (Nat.Prime p)] {w : ZMod p → ℝ} {f : ZMod p → ℂ}


theorem freeze_marked (hr : 0 < r) (hp : r < p) (γ : Fin m → ZMod p)
    (hw : ∀ t, 0 < w t) (hm : (𝔼 t, w t) = 1)
    (hf : Bdd f) (E : X p r → Prop) (V : X p r → Vec m →ₗ[ℝ] ℝ) :
    ∃ (a : X p r) (b : Fin (copiesDiag r) → ZMod p),
      |maskedMean γ w f E V|^(2^r*copiesDiag r) ≤
        maskedMean γ w f (active E a b (commonSlope r)) (phase V a b (commonSlope r)) := by
  obtain ⟨Ω,_,_,a,b,h⟩ := masked_jensen (m:=m) hr hp
  let L (S : X p r → Prop) (U : X p r → Vec m →ₗ[ℝ] ℝ) (t x y : ZMod p) :=
    (𝔼 h, avg (fourthFn f x y t) h * masked S (fun z => e (-(U z (centered γ t)))) h).re
  have hk : 0 < 2^r * copiesDiag r := Nat.mul_pos (by positivity) (pow_pos (Nat.factorial_pos _) _)
  obtain ⟨i,hi⟩ := Freeze.common w (L E V)
    (fun i => L (active E (a i) (b i) (commonSlope r)) (phase V (a i) (b i) (commonSlope r)))
    (fun t => (hw t).le) hm hk (fun t x y =>
      (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _).trans
        (h (fourthFn f x y t) (fourthFn_bdd hf _ _ _) E V (centered γ t)))
  exact ⟨a i,b i,hi⟩

#print axioms freeze_marked

end Cyclic.Orders.Joint.Polarize
end
