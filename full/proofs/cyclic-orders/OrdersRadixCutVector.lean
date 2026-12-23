import OrdersRadixRootScalar

/-! Take bounded representatives of all three kinds of
terms with fixed offsets. The lift for an omitted term is a
function of that term alone and its assigned offset. -/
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


def cutVec (a : ℝ) (x : Vec d) : Vec d := fun h => rowCut a (x h)

lemma cut_integral (a : ℝ) (x : Vec d) : Nil.integral (x-cutVec a x) := by
  intro i
  exact ⟨⌊x i-a⌋,by rw [Pi.sub_apply,cutVec,rowCut,sub_sub_cancel]⟩

lemma cut_bound {a : ℝ} (ha : |a| ≤ 1) (x : Vec d) (i : Fin d) :
    |cutVec a x i| ≤ 2 :=
  rowCut_bound ha _

theorem cut_decomposition (C : Vec d →ₗ[ℝ] ℝ) (A₀ : ℝ) (A : I → ℝ) (L : J → ℝ)
    {X : ℝ} (hx : X = C H + A₀ + (∑ i, (m i:ℝ) * A i) + ∑ j, L j)
    (hh : Nil.integral (H - rootSum m D₀ D E)) (a₀ : ℝ) (a : I → ℝ) (b : J → ℝ) :
    let W₀ := cutVec a₀ D₀
    let W := fun i => cutVec (a i) (D i)
    let V := fun j => cutVec (b j) (E j)
    Nil.integral (rootCarry H m W₀ W V) ∧
      X = boundedPart C m A₀ A W₀ W + C (rootCarry H m W₀ W V) +
        ∑ j, (L j + C (V j)) :=
  root_decomposition C A₀ A L hx hh (cut_integral a₀ D₀)
    (fun i => cut_integral (a i) (D i)) (fun j => cut_integral (b j) (E j))

#print axioms cut_integral
#print axioms cut_bound
#print axioms cut_decomposition

end Cyclic.Orders.Joint.Radix
end
