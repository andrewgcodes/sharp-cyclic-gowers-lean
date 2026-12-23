import OrdersArrayLiftIntegerGauge

/-! Conjugation of a constant has a spare unit of weight
in every coordinate. This follows from the filtered commutator
bound without imposing any degree bound on the constant itself. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}


lemma Filtered.as_family (h : Filtered w 1 X) : Family w X := by
  intro a
  obtain ⟨P,hp,he⟩ := h a
  refine ⟨P,?_,he⟩
  rcases hp with rfl|hp
  · simp
  omega

lemma twisted_comm (G : Model d) (X : Sample m → Vec d) (x : Vec d) (z : Sample m) :
    G.mul (G.comm (G.inv (X z)) x) x = twisted G X x z := by
  rw [Model.comm,G.inv_prod,G.inv_inv,← G.assoc _ (X z) (G.inv x),
    G.inv_mul_cancel_right,G.assoc]
  rfl

theorem twisted_family (hX : Filtered G.w 0 X) (x : Vec d) :
    Family G.w (twisted G X x) := by
  have hx : Filtered G.w 1 (m:=m) (fun _ => x) :=
    filtered_one G.positive (fun a => constant (x a) _)
  have hc := filtered_comm G (filtered_inv G hX) hx
  have ht := (filtered_mul G hc hx).as_family
  simpa only [twisted_comm] using ht

theorem twisted_mul (G : Model d) (X : Sample m → Vec d) (x y : Vec d) (z : Sample m) :
    twisted G X (G.mul x y) z = G.mul (twisted G X x z) (twisted G X y z) := by
  simp only [twisted,G.assoc,G.mul_inv_cancel]

#print axioms Filtered.as_family
#print axioms twisted_comm
#print axioms twisted_family
#print axioms twisted_mul

end Cyclic.Orders.Joint.ArrayLift
end
