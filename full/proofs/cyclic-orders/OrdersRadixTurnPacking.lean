import OrdersRadixRecoverMeasured

/-! Pack arbitrary real turns by rounding backwards from
the last request. Adding an integer to the tail at the next
step leaves all later requests unchanged modulo one. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {B m d : ℕ} {ε : ℝ}


def Approximates (ε : ℝ) (x y : ℝ) := ∃ z : ℤ, |x-y-z| ≤ ε

lemma round_error {B : ℕ} (hB : 0 < B) (x : ℝ) :
    |(round (B*x):ℝ)/B - x| ≤ 1/(2*(B:ℝ)) := by
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr hB
  rw [← div_div,le_div_iff₀ hp,show ∀ t : ℝ, |t| * B = |t*B| from fun t => by rw [abs_mul,abs_of_pos hp],sub_mul,
    div_mul_cancel₀ _ hp.ne',abs_sub_comm,mul_comm x]
  exact abs_sub_round _

theorem turn_packing (hB : 0 < B) (t : Fin m → ℝ) :
    ∃ y : ℝ, ∀ i : Fin m, Approximates (1/(2*(B:ℝ))) ((B:ℝ)^i.val*y) (t i) := by
  induction m with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := ih (fun i => t i.succ)
    let z := round (B*t 0-a)
    let y := ((z:ℝ)+a)/B
    have hp : (0:ℝ) < B := Nat.cast_pos.mpr hB
    have hy : (B:ℝ)*y = z+a := by
      rw [show y = ((z:ℝ)+a)/B from rfl,← mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']
    refine ⟨y,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨0,?_⟩
      rw [Fin.val_zero,pow_zero,one_mul,Int.cast_zero,sub_zero,← div_div,
        le_div_iff₀ hp,show ∀ t : ℝ, |t| * B = |t*B| from fun t => by rw [abs_mul,abs_of_pos hp],sub_mul,mul_comm y,hy,
        show (z:ℝ)+a-t 0*B = -((B:ℝ)*t 0-a-z) by ring,abs_neg]
      exact abs_sub_round _
    | succ j =>
      obtain ⟨b,hb⟩ := ha j
      refine ⟨(B:ℤ)^j.val*z+b,?_⟩
      rw [Fin.val_succ,pow_succ,mul_assoc,hy,Int.cast_add,Int.cast_mul,Int.cast_pow,
        Int.cast_natCast,mul_add]
      rw [show (B:ℝ)^j.val*z+(B:ℝ)^j.val*a-t j.succ-((B:ℝ)^j.val*z+b) =
        (B:ℝ)^j.val*a-t j.succ-b by ring]
      exact hb

#print axioms round_error
#print axioms turn_packing

end Cyclic.Orders.Joint.Radix
end
