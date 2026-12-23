import OrdersClockCodeRecover

/-! Return to the original input values by charging
one additive defect. An additional label identifies the
corresponding center. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)



def Patch (n : ℕ) (W : Vec d) (f : ZMod m → ℝ) :=
  ∃ (q r : ℕ) (z : ZMod m → Fin r → ℤ) (P : Fin r → ℝ) (c : ℝ) (S : ZMod m → Prop),
    1 ≤ q ∧ q ≤ 2^n ∧ Tuple n z ∧ eps n ≤ pr S ∧
      ∀ x, S x → IBox n W (q • f x - (c + eval P (z x)))

omit [NeZero m] in
theorem unshift {x : ZMod m} {q : ℕ} {c R : ℝ} (hq : q ≤ 2^b)
    {a : ZMod m} {u : ℝ} (h : IBox n W (f x + f a - f (x+a) - u))
    (h₀ : IBox k W (q • f (x+a) - (c + R))) :
    IBox (max (b+n) k + 1) W (q • f x - (c - q • f a + q • u + R)) := by
  obtain ⟨z,hz,hx⟩ := h
  have hh : IBox (b+n) W (q • (f x + f a - f (x+a) - u)) := by
    rw [hx]
    exact ⟨_,Denom.Exact.scale_bound hz hq,Denom.Exact.ev_scale _ _ _⟩
  have ht := NearFour.Three.box_add (hh.mono (le_max_left _ k)) (h₀.mono (le_max_right (b+n) _))
  convert ht using 1
  simp only [smul_sub,smul_add]
  abel

#print axioms unshift
end Cyclic.Orders.Joint.Digits
end
