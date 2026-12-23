import OrdersArrayLiftRoundLayer

/-! Reduce one weight at a time using the integral
multiplication law. The resulting right correction is an
integer polynomial family before evaluation. -/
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


theorem reduce_integer (h : IntegerLaw G) (hx : Filtered G.w 0 X) (k : ℕ) :
    ∃ B I : Sample m → Vec d, Filtered G.w 0 B ∧ Filtered G.w 0 I ∧
      IntegerFamily I ∧
      (∀ z, B z = G.mul (X z) (I z)) ∧ Reduced G k B := by
  induction k with
  | zero =>
    exact ⟨X,fun _ => 0,hx,fun _ => Depth.zero _ _,IntegerFamily.constant Nil.integral_zero,
      fun z => (G.mul_zero (X z)).symm,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨B,I,hb,hi,hz,he,hr⟩ := ih
    obtain ⟨Y,hy,hyz,hl,hs⟩ := round_layer G hb k
    refine ⟨_,_,filtered_mul G hb hy,filtered_mul G hi hy,
      IntegerFamily.mul h hz hyz,?_,reduce_next G hr hl hs⟩
    intro z
    rw [he,G.assoc]

theorem integer_gauge (h : IntegerLaw G) (hx : Filtered G.w 0 X) :
    ∃ I : Sample m → Vec d, Filtered G.w 0 I ∧ IntegerFamily I ∧
      ∀ a, Small (G.w a) (fun z => G.mul (X z) (I z) a) := by
  obtain ⟨B,I,_,hi,hz,he,hr⟩ := reduce_integer h hx (G.step+1)
  refine ⟨I,hi,hz,fun a => ?_⟩
  have hb := hr a (Nat.lt_succ_of_le (G.degree a))
  simpa only [he] using hb

#print axioms reduce_integer
#print axioms integer_gauge

end Cyclic.Orders.Joint.ArrayLift
end
