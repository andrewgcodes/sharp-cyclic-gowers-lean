import OrdersRadixPackedNorm
import OrdersCoefficientsFreiman

/-! Multiplication by an affine high coordinate raises
the Boolean degree by at most one. All arithmetic stays
in the coefficient ring, including composite moduli. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}


lemma low_factor {q : Word k → ZMod P} (hq : low s q) (a : ZMod P) :
    low s (fun w => q w * a) := by
  rw [Completion.low_iff] at hq ⊢
  intro u hu
  have he := congrArg (fun x : ZMod P => x*a) (hq u hu)
  simpa only [Completion.variation,Finset.sum_mul,zsmul_eq_mul,mul_assoc,zero_mul] using he

theorem low_high {q : Word k → ZMod P} (hq : low s q) (z : Params k (ZMod P)) :
    low (s+1) (fun w => q w * slot w z) := by
  have hb : low (s+1) (fun w => q w * z.2) :=
    Completion.low_iff.mpr fun u hu =>
      Completion.low_iff.mp (low_factor hq z.2) u (by omega)
  have hs := Coefficients.Grid.low_sum (fun i w => if i ∈ w then q w * z.1 i else 0)
    (fun i => Coefficients.Grid.low_bit (low_factor hq (z.1 i)) i)
  have he (w : Word k) :
      q w * slot w z = q w * z.2 + ∑ i, if i ∈ w then q w * z.1 i else 0 := by
    rw [← sum_filter,show univ.filter (fun i => i ∈ w) = w by ext; simp]
    simp only [slot,vertex,mul_add,mul_sum]
  simp_rw [he]
  exact Coefficients.Grid.low_add hb hs

#print axioms low_factor
#print axioms low_high

end Cyclic.Orders.Joint.Radix
end
