import OrdersUnitsFlagRate
import OrdersShortFlag

/-! For each fixed order, the logarithmic number of long slots is
obtained by testing a grid of side 2^(t^(r+1)). The dual cutoff also
includes the distortion of the reduced basis. The grid size cancels
from the final rank bound. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Module NearFour.Exact.KernelGrid
set_option autoImplicit false

theorem projectionCut_of_seysen (r : ℕ) (hr : 2 ≤ r) (hs : Seysen (r+1)) :
    ProjectionCut r := by
  intro A hA
  obtain ⟨S,_,reduce⟩ := hs A hA
  refine ⟨CutRate.budget (r+1) A S,by unfold CutRate.budget;omega,?_⟩
  intro t ht d h hd hh B hi hb
  let k := finrank ℝ B.ker
  have hk : k ≤ d := B.ker.finrank_le.trans_eq (finrank_fin_fun ℝ)
  have hspan := span_eq B hi
  obtain ⟨β,v,hβ,hv,he,_,hK,hδ⟩ :=
    reduce t ht (hk.trans hd) (lattice B) (finite_ball B) (by rw [hspan])
  let T : System B k ((2:ℝ)^(S*t^2)) := ⟨rfl,β,v,hβ,hv,
    fun x hx => he x (by rw [hspan];exact hx),hK,hδ⟩
  obtain ⟨u,hu,b,hb₁,hb₂,hb₃⟩ := T.cut (by positivity) (t^(r+1)) (A*t^2) hi hb
  refine ⟨u,CutRate.count ht hd hu,b,hb₁,?_,?_⟩
  · intro x
    exact (hb₂ x).trans (mul_le_mul_of_nonneg_right (CutRate.operator ht hh) (norm_nonneg x))
  intro x hx hx'
  obtain ⟨z,hz,hz',hz'',hbound⟩ := hb₃ x hx hx'
  exact ⟨z,hz,hz',hz'',hbound.trans (CutRate.rounding (by omega) ht (hk.trans hd))⟩

theorem projectionCut (r : ℕ) (hr : 2 ≤ r) : ProjectionCut r :=
  projectionCut_of_seysen r hr (seysen (r+1))

#print axioms projectionCut_of_seysen
#print axioms projectionCut
end Cyclic.Orders.Flag
end
