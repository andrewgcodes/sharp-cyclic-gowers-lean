import OrdersDescentQualitativeDefs
import OrdersControlTransferChar
import GowersFourier

/-! In order two a single fixed readout on the circle suffices. The
selected Fourier frequency only changes the trajectory. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Control.Period (angle frequency)
open scoped Classical
set_option autoImplicit false

theorem weak_two : Weak 2 := by
  intro δ hd _
  let G := Transfer.circle 2 le_rfl
  obtain ⟨F,hF,hb,hl⟩ := (Transfer.angle_bound (s := 2) le_rfl).quotient (by norm_num)
  let A : Entry 2 := ⟨1,G,rfl,⟨F,hl.continuous⟩,hb⟩
  refine ⟨δ^2,{A},0,by positivity,?_⟩
  intro p _ _ _ f hf h
  obtain ⟨a,ha⟩ := Gowers.U2_correlation hf
  have hp : G.Linear p (frequency a) := by
    unfold G Model.Linear
    rw [Transfer.freq_pow]
    exact Control.Period.frequency_linear a
  obtain ⟨g,hg⟩ := cycle_of_linear hp
  have ht : A.term g = Gowers.chi a := by
    funext x
    change F (G.project (g.rep x)) = _
    rw [G.project_eq.mpr (hg x),hF,Model.orbit]
    unfold G
    rw [Transfer.freq_pow]
    exact Control.Period.angle_chi a x
  refine ⟨A,Finset.mem_singleton_self _,g,?_⟩
  rw [ht]
  exact (pow_le_pow_left₀ hd.le h 2).trans ha

theorem qualitative_two : Qualitative 2 := weak_two.qualitative

#print axioms weak_two
#print axioms qualitative_two
end Cyclic.Orders.Nil.Balance
end
