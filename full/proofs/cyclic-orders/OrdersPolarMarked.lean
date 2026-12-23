import OrdersPolarClock

/-! Use a zero signal off the marked set. Positive
fourth mass then forces the mark and agrees exactly with
the mass of the original derivative there. -/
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

def marked (E : X p r → Prop) (f : ZMod p → ℂ) (h : X p r) : ZMod p → ℂ :=
  if E h then der f h else 0

lemma marked_bound (E : X p r → Prop) {f : ZMod p → ℂ} (hf : Bdd f) (h : X p r) :
    Bdd (marked E f h) := by
  unfold marked
  split
  · exact der_bound hf h
  intro x
  simp

variable [NeZero p]

lemma amount_zero (P : ZMod p → Prop) : amount (0 : ZMod p → ℂ) P = 0 := by
  simp [amount,hat]

theorem marked_good (E : X p r → Prop) (f : ZMod p → ℂ)
    (V : X p r → Vec m →ₗ[ℝ] ℝ) (h : X p r) :
    good j (marked E f) γ χ V h ↔ E h ∧ good j (der f) γ χ V h := by
  by_cases hh : E h
  · simp only [good,marked,hh,if_true,true_and]
  simp only [good,marked,hh,if_false,amount_zero,false_and,iff_false]
  exact not_le.mpr (eps_pos j)

theorem marked_weight (γ : Fin m → ZMod p) (w : ZMod p → ℝ)
    (f : ZMod p → ℂ) (E : X p r → Prop) (h : X p r) (V : X p r → Vec m →ₗ[ℝ] ℝ) :
    (𝔼 t, w t * ((𝔼 a, 𝔼 b, avg (fourthFn f a b t) h) *
      masked E (fun x => e (-(V x (centered γ t)))) h).re) =
      weighted γ w (fun ξ => ‖hat (marked E f h) ξ‖^4) (V h) := by
  by_cases hh : E h
  · simpa only [masked,marked,if_pos hh] using fourth_weight γ w f h (V h)
  simp [marked,masked,hh,weighted,hat]

#print axioms marked_bound
#print axioms marked_good
#print axioms marked_weight

end Cyclic.Orders.Joint.Polarize
end
