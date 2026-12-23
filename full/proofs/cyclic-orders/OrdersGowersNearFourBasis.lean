import OrdersGowersNearFourBasisRank
import OrdersGowersNearFourBasisDet

/-! Choose a base in the retained set and maximize the determinant
of a frame of its actual differences. The rational coordinate maps
respect every equality of differences before conversion to reals. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Module Sharp
open scoped Classical BigOperators
set_option autoImplicit false

theorem affine_basis : AffineBasis := by
  intro A hA
  refine ⟨121*A,by omega,?_⟩
  intro n hn p _ I J V _ _ _ _ _ u hi f φ hj _ hφ
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ ℝ)
  let _ : IsScalarTower ℚ ℝ V := IsScalarTower.of_compHom ℚ ℝ V
  obtain ⟨S,W,hW,hr,hS,hf⟩ := Frame.thin (n := A*n) (Nat.mul_pos hA (by omega)) u hi f φ hj hφ
  obtain ⟨i₀,hi₀⟩ := Cube.pr_exists ((eps_pos _).trans_le hS)
  let _ : Nonempty (Subtype S) := ⟨⟨i₀,hi₀⟩⟩
  let g (x : Subtype S) := f x.val - f i₀
  have hmem (x) : g x ∈ W := W.sub_mem (hf _ x.property) (hf i₀ hi₀)
  obtain ⟨r,hr',v,c,hb,he,hadd⟩ := Frame.bounded g W hmem
  let coeff (x : I) : Vec r :=
    if h : S x then fun i => (c ⟨x,h⟩ i : ℝ) else 0
  rw [Nat.mul_assoc]
  refine ⟨S,i₀,r,fun i => (v i).val,coeff,hS,hi₀,fun i => (v i).property,hr'.trans hr,?_,?_,?_⟩
  · intro x hx i
    simp only [coeff,dif_pos hx]
    exact_mod_cast hb ⟨x,hx⟩ i
  · intro x hx
    simpa only [coeff,dif_pos hx,Rat.cast_smul_eq_qsmul ℝ,g] using he ⟨x,hx⟩
  intro a b z w ha hb hz hw h
  have heq : g ⟨a,ha⟩ - g ⟨b,hb⟩ = g ⟨z,hz⟩ - g ⟨w,hw⟩ := by
    simp only [g,sub_sub_sub_cancel_right]
    exact (hφ a b z w h).2
  funext i
  have hci := congrFun (hadd _ _ _ _ heq) i
  simp only [Pi.sub_apply] at hci
  simp only [coeff,dif_pos ha,dif_pos hb,dif_pos hz,dif_pos hw,Pi.sub_apply]
  exact_mod_cast hci

#print axioms affine_basis
end Cyclic.Orders.NearFour.Metric
end
