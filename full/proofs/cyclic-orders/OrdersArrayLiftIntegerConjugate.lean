import OrdersArrayLiftIntegerFamilies

/-! The integer multiplication law propagates through
the triangular inverse recursion. Consequently conjugating
an integral constant preserves all integer coefficients. -/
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


theorem IntegerFamily.mul (h : IntegerLaw G) (hx : IntegerFamily X) (hy : IntegerFamily Y) :
    IntegerFamily (fun z => G.mul (X z) (Y z)) := by
  choose P hp he using hx
  choose Q hq hf using hy
  intro a
  obtain ⟨R,hr,hd⟩ := (h a).substitute hp hq
  refine ⟨R,hr,fun z => ?_⟩
  simp only [hd,he,hf]

theorem IntegerFamily.inv (h : IntegerLaw G) (hx : IntegerFamily X) :
    IntegerFamily (fun z => G.inv (X z)) := by
  suffices ∀ n, IntegerFamily (fun z => G.solve (X z) n) from this G.step
  intro n
  induction n with
  | zero => exact IntegerFamily.constant Nil.integral_zero
  | succ n ih => exact ih.sub (IntegerFamily.mul h hx ih)

def twisted (G : Model d) (X : Sample m → Vec d) (x : Vec d) (z : Sample m) :=
  G.mul (G.inv (X z)) (G.mul x (X z))

theorem twisted_integral (h : IntegerLaw G) (hX : IntegerFamily X)
    {x : Vec d} (hx : Nil.integral x) : IntegerFamily (twisted G X x) :=
  IntegerFamily.mul h (IntegerFamily.inv h hX)
    (IntegerFamily.mul h (IntegerFamily.constant hx) hX)

#print axioms IntegerFamily.mul
#print axioms IntegerFamily.inv
#print axioms twisted_integral

end Cyclic.Orders.Joint.ArrayLift
end
