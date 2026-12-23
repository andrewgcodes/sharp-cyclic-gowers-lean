import OrdersPolarCommon

/-! The six ordered monomials form one linear
observation of a trilinear map on the common visible
coordinates. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (BiAffine)
variable {l s : ℕ}
open NearFour (Freiman)
open NearFour.Exact (Extends Tri)
open NearFour.Exact.Axis (pull eval_pull)
open Response (MeasuredGraph toSteps)
variable {d : ℕ}


def average (v : Fin 3 → Vec d) : Tri d →ₗ[ℝ] ℝ where
  toFun T := (T (v 0) (v 1) (v 2) + T (v 0) (v 2) (v 1) +
    T (v 1) (v 0) (v 2) + T (v 1) (v 2) (v 0) +
    T (v 2) (v 0) (v 1) + T (v 2) (v 1) (v 0))/6
  map_add' := by intros;simp only [LinearMap.add_apply];ring
  map_smul' := by intros;simp only [LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def ordered (M : Vec d →ₗ[ℝ] ℝ) (Q : BiAffine l s)
    (L : Vec d →ₗ[ℝ] Vec l) (R : Vec d →ₗ[ℝ] Vec s) : Tri d :=
  M.smulRight (pull Q L R).bil

lemma average_ordered (v : Fin 3 → Vec d) (M : Vec d →ₗ[ℝ] ℝ) (Q : BiAffine l s)
    (L : Vec d →ₗ[ℝ] Vec l) (R : Vec d →ₗ[ℝ] Vec s) :
    average v (ordered M Q L R) = permutationSum Q (M ∘ v) (L ∘ v) (R ∘ v) / 6 := by
  change (M (v 0) * Q.bil (L (v 1)) (R (v 2)) +
    M (v 0) * Q.bil (L (v 2)) (R (v 1)) +
    M (v 1) * Q.bil (L (v 0)) (R (v 2)) +
    M (v 1) * Q.bil (L (v 2)) (R (v 0)) +
    M (v 2) * Q.bil (L (v 0)) (R (v 1)) +
    M (v 2) * Q.bil (L (v 1)) (R (v 0))) / 6 = _
  simp only [permutationSum,cross,Function.comp_apply]
  ring

theorem average_lift (M : Vec m →ₗ[ℝ] ℝ) (Q : BiAffine l s)
    {U : ZMod p → Vec m} {X : ZMod p → Vec l} {Y : ZMod p → Vec s}
    {Z : ZMod p → Vec d} (hu : Extends U Z) (hx : Extends X Z) (hy : Extends Y Z) :
    ∃ T : Tri d, ∀ h : Fin 3 → ZMod p, average (Z ∘ h) T =
      permutationSum Q (fun i => M (U (h i))) (X ∘ h) (Y ∘ h) / 6 := by
  obtain ⟨P,hP⟩ := hu
  obtain ⟨L,hL⟩ := hx
  obtain ⟨R,hR⟩ := hy
  refine ⟨ordered (M.comp P) Q L R,fun h => ?_⟩
  rw [average_ordered]
  simp only [Function.comp_def,LinearMap.comp_apply,hP,hL,hR]

#print axioms average_ordered
#print axioms average_lift

end Cyclic.Orders.Joint.Polarize
end
