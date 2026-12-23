import OrdersNearDefs
import OrdersPartnersTransfer

noncomputable section
namespace Cyclic.Orders.Near
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {Ω H : Type} [Fintype Ω] [Fintype H] {ν : Law Ω} {X Y : Ω → H}

theorem KL_pair_marginals (ν : Law Ω) (X Y : Ω → H) :
    (ν.map (fun x => (X x,Y x))).KL ((ν.map X).prod (ν.map Y)) = ν.MI X Y := by
  simp only [Law.KL,Law.MI,Law.ent,Law.H,Law.avg_map,pair,← Law.avg_add,← Law.avg_sub]
  apply ν.avg_congr
  intro x hx
  rw [Law.prod_mass,Real.log_mul (ν.mass_map_pos X hx).ne' (ν.mass_map_pos Y hx).ne']
  unfold pair
  ring

variable [Nonempty Ω] [Nonempty H]

/-- Each marginal deficit is removed from the joint cost. -/
lemma MI_le_uniform (hxy : (Law.unif Ω).map (fun x => (X x,Y x)) = Law.unif (H × H)) :
    ν.MI X Y ≤ ν.KL (Law.unif Ω) := by
  have hd := divAt_le (sublaw_unif ν) (fun x => (X x,Y x))
  rw [divAt,hxy,Law.KL_unif] at hd
  have hcard : Real.log (Fintype.card (H × H)) =
      Real.log (Fintype.card H) + Real.log (Fintype.card H) := by
    rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  rw [hcard] at hd
  rw [Law.MI,Law.ent,Law.ent,Law.ent]
  unfold pair
  exact (sub_le_sub (add_le_add (ν.map X).H_card (ν.map Y).H_card) le_rfl).trans hd

theorem pair_transfer
    (hxy : (Law.unif Ω).map (fun x => (X x,Y x)) = Law.unif (H × H))
    (E : H × H → Prop) {t : ℝ}
    (he : ((ν.map X).prod (ν.map Y)).probability E ≤ Real.exp (-t)) :
    t * ν.probability (fun x => E (X x,Y x)) ≤ ν.KL (Law.unif Ω) + 1 := by
  have hs : sublaw (ν.map (fun x => (X x,Y x))) ((ν.map X).prod (ν.map Y)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (ν.map_support _ z).mp hz
    rw [Law.prod_mass]
    exact mul_pos (ν.mass_map_pos X hx) (ν.mass_map_pos Y hx)
  have hl := KL_event hs E he
  rw [KL_pair_marginals] at hl
  simpa only [Law.probability,Law.avg_map] using!
    hl.trans (add_le_add_left (MI_le_uniform (ν := ν) hxy) 1)

#print axioms MI_le_uniform
#print axioms pair_transfer

end Cyclic.Orders.Near
end
