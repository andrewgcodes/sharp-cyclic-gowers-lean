import OrdersRadixDigitTests

/-! Remove the integer periods of the three types of terms
before applying any real functional. The signed coefficients of the
middle terms are actual integers at each input. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec)
open ArrayLift (Whole)
variable {d n U : ℕ} {I J : Type} [Fintype I] [Fintype J]
variable {m : I → ℤ} {H D₀ W₀ : Vec d}
  {D W : I → Vec d} {E V : J → Vec d}


def rootSum (m : I → ℤ) (D₀ : Vec d) (D : I → Vec d) (E : J → Vec d) :=
  D₀ + (∑ i, (m i:ℝ) • D i) + ∑ j, E j

def rootCarry (H : Vec d) (m : I → ℤ) (W₀ : Vec d) (W : I → Vec d) (V : J → Vec d) :=
  H - rootSum m W₀ W V

lemma root_sum_sub (m : I → ℤ) (D₀ W₀ : Vec d) (D W : I → Vec d) (E V : J → Vec d) :
    rootSum m D₀ D E - rootSum m W₀ W V = rootSum m (D₀-W₀) (D-W) (E-V) := by
  simp only [rootSum,Pi.sub_apply,smul_sub,sum_sub_distrib]
  abel

lemma root_integral (m : I → ℤ) (h₀ : Nil.integral D₀)
    (hd : ∀ i, Nil.integral (D i)) (he : ∀ j, Nil.integral (E j)) :
    Nil.integral (rootSum m D₀ D E) := by
  intro a
  simp only [rootSum,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have h₁ : Whole (∑ i, (m i:ℝ) * D i a) :=
    Whole.sum _ fun i => Whole.mul ⟨m i,rfl⟩ (hd i a)
  have h₂ : Whole (∑ j, E j a) := Whole.sum _ fun j => he j a
  exact Whole.add (Whole.add (h₀ a) h₁) h₂

theorem carry_integral (hh : Nil.integral (H - rootSum m D₀ D E))
    (h₀ : Nil.integral (D₀-W₀)) (hd : ∀ i, Nil.integral (D i-W i))
    (he : ∀ j, Nil.integral (E j-V j)) : Nil.integral (rootCarry H m W₀ W V) := by
  have hs : Nil.integral (rootSum m D₀ D E - rootSum m W₀ W V) := by
    rw [root_sum_sub]
    exact root_integral m h₀ (D:=D-W) (E:=E-V) hd he
  have h := hh.sub (Nil.integral_zero.sub hs)
  simpa only [rootCarry,zero_sub,sub_neg_eq_add,sub_add_sub_cancel] using h

#print axioms root_sum_sub
#print axioms root_integral
#print axioms carry_integral

end Cyclic.Orders.Joint.Radix
end
