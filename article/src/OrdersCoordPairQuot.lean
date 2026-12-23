import OrdersCoordLayerMap
import OrdersCoordPairKernel

/-! After passing to the quotient by the first-copy kernel, the
diagonal kernel gives an ideal of low codimension centralizing
the second layer. The rank and codimension use the same bound. -/
noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Cyclic.Sharp.Vertical Module
open scoped Classical
set_option autoImplicit false
variable {d e R : ℕ} (G : Model d) (L : Submodule ℚ (VecQ (dim G)))

variable {J : Model e} {π : G.Hom J} (hπ : Model.Strict π)
  (hker : ∀ x, π.toFun x = 0 ↔ G.log x ∈ realSpace (N G L))

include hπ hker in
theorem quotient_second :
    finrank ℚ (J.layerQ 2) ≤ finrank ℚ (VecQ (dim G) ⧸ L) := by
  have h := hπ.layerQ_dim hker 2
  rw [inf_eq_left.mpr (N_le G L)] at h
  have := dim_N G L
  omega

include hker in
theorem quotient_commute (hL : (H G).ideal L) (x y : Vec e)
    (hx : J.log x ∈ realSpace ((K G L).map (π.logQ hπ.cont))) (hy : J.level 2 y) :
    J.mul x y = J.mul y x := by
  obtain ⟨t,ht,rfl⟩ := (π.log_mem_map hπ.cont _ _).mp hx
  obtain ⟨v,hv,rfl⟩ := hπ.onto 2 y hy
  have he := (hker _).mpr (comm_mem_N G L hL ht hv)
  rw [π.comm,Model.comm] at he
  exact (J.inv_mul_cancel_right _ _).symm.trans
    ((congrArg (fun z => J.mul z _) he).trans (J.zero_mul _))

theorem quotient_bounds (hL : (H G).ideal L)
    (hR : finrank ℚ (VecQ (dim G) ⧸ L) ≤ R)
    {J : Model e} {π : G.Hom J} (hπ : Model.Strict π)
    (hker : ∀ x, π.toFun x = 0 ↔ G.log x ∈ realSpace (N G L)) :
    finrank ℚ (J.layerQ 2) ≤ R ∧
      ∃ K' : Submodule ℚ (VecQ e), J.ideal K' ∧ finrank ℚ (VecQ e ⧸ K') ≤ R ∧
        ∀ x y, J.log x ∈ realSpace K' → J.level 2 y → J.mul x y = J.mul y x :=
  ⟨(quotient_second G L hπ hker).trans hR,_,hπ.ideal_map (K_ideal G L hL),
    (hπ.codim_map_le _).trans ((codim_K G L).trans hR),quotient_commute G L hπ hker hL⟩

#print axioms quotient_second
#print axioms quotient_commute
#print axioms quotient_bounds
end Cyclic.Orders.Nil.Pair
