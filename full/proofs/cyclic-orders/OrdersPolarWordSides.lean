import OrdersPolarIntegerProduct

/-! Bound the third discrepancy in each translate
using only its eight actual vertex values. The side may vary
by coordinate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open Response (MeasuredGraph toSteps)
open Response.Refine (left right shadow)
open NearFour (Freiman)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (s : Fin 3)
    {h : X p 3} {w : Word 3} {i k : Fin 3}
variable (M : Vec G.S.d →ₗ[ℝ] ℝ)
variable (z : ZMod p → ZMod p → ℤ)
variable {N : ℕ}


lemma integer_side (hh : G.T h)
    (hz : ∀ x y, shadow G.D s x y → (z x y).natAbs ≤ N)
    (j : Fin (copiesDiag 3)) (w : Word 3) :
    (integerAt G s z h j w).natAbs ≤ N :=
  hz _ _ (pointOn_used G s hh j w)

theorem discrepancy_side (hh : G.T h)
    (hz : ∀ x y, shadow G.D s x y → (z x y).natAbs ≤ N) (j : Fin (copiesDiag 3)) :
    (discrepancy G s z h j).natAbs ≤ 8*N := by
  have h₀ := integer_side G s z hh hz j ∅
  have h₁ := integer_side G s z hh hz j {0}
  have h₂ := integer_side G s z hh hz j {1}
  have h₃ := integer_side G s z hh hz j {2}
  have h₄ := integer_side G s z hh hz j {0,1}
  have h₅ := integer_side G s z hh hz j {0,2}
  have h₆ := integer_side G s z hh hz j {1,2}
  have h₇ := integer_side G s z hh hz j {0,1,2}
  dsimp only [discrepancy]
  omega

theorem kappa_side (hh : G.T h)
    (hz : ∀ x y, shadow G.D s x y → (z x y).natAbs ≤ N)
    (j : Fin (copiesDiag 3)) (he : i ≠ k) :
    (kappa G s z (h i) (h k) j).natAbs ≤ 4*N := by
  have e : kappa G s z (h i) (h k) j =
      integerAt G s z h j {i,k} - integerAt G s z h j {i} -
        integerAt G s z h j {k} + integerAt G s z h j ∅ := by
    apply Int.cast_injective (α:=ℝ)
    rw [← kappa_real G s z h j he,Int.cast_add,Int.cast_sub,Int.cast_sub]
    rfl
  rw [e]
  have h₀ := integer_side G s z hh hz j ∅
  have h₁ := integer_side G s z hh hz j {i}
  have h₂ := integer_side G s z hh hz j {k}
  have h₃ := integer_side G s z hh hz j {i,k}
  omega

#print axioms discrepancy_side
#print axioms kappa_side

end Cyclic.Orders.Joint.Polarize
end
