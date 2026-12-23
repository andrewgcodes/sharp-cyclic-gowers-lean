import OrdersUnitsNearFourReadCost

/-! The discrepancy on each axis is used once at the absolute value
of the coefficient. Multiplying the fitted affine error by the signed
coefficient therefore leaves a bound independent of the axis length. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope.WordRead
open Finset
set_option autoImplicit false
variable {r m s d : ℕ}

def embed : ℝ →+ Y r where
  toFun x := (x,0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (zero_add _).symm

lemma axis_identity (D : ℕ) (l : ℤ) (H A C : Y r) :
    D • (l.sign • (H - l.natAbs • A)) + l • (D • A - C) =
      D • (l.sign • H) - l • C := by
  rw [smul_sub,sign_natAbs,smul_sub,smul_sub,smul_comm D l]
  abel

lemma identity (B : Vec s →ₗ[ℝ] Vec m) (c : Fin m → Y r) (L : Vec d →ₗ[ℝ] Fin m → Y r)
    (z : Vec d) (y : Vec s) {l : Fin m → ℤ} (hl : ∀ i, (l i:ℝ) = B y i)
    (D : ℕ) (D₀ f : ℝ) (H : Fin m → ℝ) (A : Fin m → Y r) :
    (((D:ℝ)*D₀*f,0) - expression B c L z y) =
      D • (D₀*f - ∑ i, (l i).sign • H i,(0 : Vec r)) +
        ∑ i, (D • ((l i).sign • ((H i,0) - (l i).natAbs • A i)) +
          l i • (D • A i - (c i + L z i))) := by
  have h₀ : ((D:ℝ)*D₀*f,(0 : Vec r)) = D • embed (r:=r) (D₀*f) := by
    rw [← map_nsmul,nsmul_eq_mul,← mul_assoc]
    rfl
  rw [integer_eval B c L z y hl,h₀]
  change _ = D • embed (r:=r) (D₀*f - ∑ i, (l i).sign • H i) + _
  simp only [axis_identity]
  simp only [map_sub,map_sum,map_zsmul,smul_sub,Finset.smul_sum,sum_sub_distrib]
  change _ = _ - (∑ i, D • ((l i).sign • embed (r:=r) (H i))) +
    ((∑ i, D • ((l i).sign • embed (r:=r) (H i))) - _)
  abel

#print axioms identity
end Cyclic.Orders.NearFour.Slope.WordRead
end
