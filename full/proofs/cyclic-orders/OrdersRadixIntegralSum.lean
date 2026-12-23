import OrdersRadixRoundPacking

/-! Combine the errors with the same integer coefficients
as the exact observations. The new error only costs the sum
of the absolute coefficients in the row. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s k p P : ℕ}
variable {B m d : ℕ} {ε : ℝ}
variable {X : Type} [Fintype X] {w : X → Fin d → ℤ} {v : Fin d → Fin m → ℝ}


def weight (c : Fin d → ℤ) : ℝ := ∑ i, |(c i:ℝ)|

def pairing (z c : Fin d → ℤ) : ℤ := ∑ i, c i * z i

lemma pairing_add (z c c' : Fin d → ℤ) :
    pairing z (c+c') = pairing z c + pairing z c' := by
  simp only [pairing,Pi.add_apply,add_mul,sum_add_distrib]

lemma Approximates.combine {x y : Fin d → ℝ} (h : ∀ i, Approximates ε (x i) (y i))
    (c : Fin d → ℤ) :
    Approximates (weight c * ε) (∑ i, (c i:ℝ)*x i) (∑ i, (c i:ℝ)*y i) := by
  choose z hz using h
  refine ⟨∑ i, c i * z i,?_⟩
  simp only [Int.cast_sum,Int.cast_mul,← sum_sub_distrib,← mul_sub,weight,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _))

theorem pack_basis (hB : 0 < B) (hP : B^(m+1) ≤ P) (v : Fin d → Fin m → ℝ) :
    ∃ z : Fin d → ℤ, ∀ (c : Fin d → ℤ) (i : Fin m),
      Approximates (weight c * (1/(B:ℝ))) ((B:ℝ)^i.val*((pairing z c:ℝ)/P))
        ((∑ j, c j • v j) i) := by
  choose z hz using fun j => rounded_packing hB hP (v j)
  refine ⟨z,fun c i => ?_⟩
  have ht := Approximates.combine (x:=fun j => (B:ℝ)^i.val*((z j:ℝ)/P))
    (y:=fun j => v j i) (fun j => hz j i) c
  rw [pairing,Int.cast_sum,sum_div,mul_sum,Finset.sum_apply]
  simp only [Int.cast_mul,Pi.smul_apply,zsmul_eq_mul]
  convert ht using 1
  apply sum_congr rfl
  intro j _
  ring

#print axioms pairing_add
#print axioms Approximates.combine
#print axioms pack_basis

end Cyclic.Orders.Joint.Radix
end
