import OrdersRecloseShear

/-! Keep the same exact real output under the
shear. A change of the mixed input needs an integrality
check only on the pulled-back test, with no condition on
the real coefficients of the readout. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
variable {d q m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Vec m →ₗ[ℝ] Vec q) (A : Vec m →ₗ[ℝ] V) (χ : Vec q →ₗ[ℝ] V)


def combined : Vec (q+m) →ₗ[ℝ] V :=
  χ.comp (Axis.fst q m) + (A + χ.comp (small B)).comp (Axis.snd q m)

theorem combined_lift (v : Vec q) (w : Vec m) :
    combined B A χ (lifted B v w) = A w + χ v := by
  simp only [combined,lifted,LinearMap.add_apply,LinearMap.comp_apply,
    Axis.fst_append,Axis.snd_append,map_sub]
  abel

def model (Q : Vec q) (w : Vec m) := insertTop m Q + shear B w

theorem lifted_residue {v Q : Vec q} {w : Vec m} (h : integral (v - (Q + B w))) :
    integral (lifted B v w - model B Q w) := by
  rw [lift_eq,model,add_sub_add_right_eq_sub,← map_sub]
  apply insert_integer
  convert h using 1
  abel

lemma shear_test (l : Vec (q+m) →ₗ[ℝ] ℝ)
    (hl : ∀ x, integral x → ∃ n : ℤ, l x = n) (w : Vec m) (hw : integral w) :
    ∃ n : ℤ, (l.comp (shear B)) w = n :=
  hl _ (shear_integer B hw)

theorem shifted_test {v Q : Vec q} {w w' : Vec m}
    (h : integral (v - (Q + B w))) (l : Vec (q+m) →ₗ[ℝ] ℝ)
    (hl : ∀ x, integral x → ∃ n : ℤ, l x = n)
    (hd : ∃ n : ℤ, (l.comp (shear B)) (w-w') = n) :
    ∃ n : ℤ, l (lifted B v w) - l (model B Q w') = n := by
  obtain ⟨a,ha⟩ := hl _ (lifted_residue B h)
  obtain ⟨b,hb⟩ := hd
  refine ⟨a+b,?_⟩
  rw [Int.cast_add,← ha,← hb,LinearMap.comp_apply,← map_add,← map_sub]
  apply congrArg l
  unfold model
  rw [map_sub]
  abel

#print axioms combined_lift
#print axioms lifted_residue
#print axioms shear_test
#print axioms shifted_test

end Cyclic.Orders.Joint.Reclose
end
