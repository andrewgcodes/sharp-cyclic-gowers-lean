import OrdersQuotDefs

/-! Fibres of a strict map of compact quotients are exactly the orbits
of the real kernel. Lattice surjectivity handles the choice of lifts. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e : ℕ}

namespace Model.Strict
variable {G : Model d} {H : Model e} {π : G.Hom H} (hπ : Strict π)

def induced (_hπ : Strict π) : G.Space → H.Space :=
  Quotient.lift (fun x : G.Point => H.project (π.toFun x))
    (fun _ _ h => H.project_eq.mpr (π.equiv (QuotientGroup.leftRel_apply.mp h)))

@[simp] theorem induced_project (x : Vec d) :
    hπ.induced (G.project x) = H.project (π.toFun x) := rfl

theorem continuous_induced : Continuous hπ.induced :=
  (QuotientGroup.isQuotientMap_mk G.lattice).continuous_iff.mpr
    (H.project_continuous.comp hπ.cont)

theorem onto_induced : Function.Surjective hπ.induced := by
  intro y
  obtain ⟨z,rfl⟩ := H.project_surjective y
  obtain ⟨x,_,he⟩ := hπ.onto 1 z (H.level_one _)
  exact ⟨G.project x,by rw [induced_project,he]⟩

theorem quotient_map : Topology.IsQuotientMap hπ.induced :=
  hπ.continuous_induced.isClosedMap.isQuotientMap hπ.continuous_induced hπ.onto_induced

theorem induced_action (z : Vec d) (x : G.Space) :
    hπ.induced (G.leftAction z x) = H.leftAction (π.toFun z) (hπ.induced x) := by
  obtain ⟨u,rfl⟩ := G.project_surjective x
  rw [G.leftAction_project,induced_project,π.mul,induced_project,H.leftAction_project]

theorem fibre_iff (x y : G.Space) :
    hπ.induced x = hπ.induced y ↔ ∃ z : Vec d, π.toFun z = 0 ∧ G.leftAction z x = y := by
  obtain ⟨u,rfl⟩ := G.project_surjective x
  obtain ⟨v,rfl⟩ := G.project_surjective y
  constructor
  · intro he
    rw [induced_project,induced_project] at he
    obtain ⟨a,ha,ha'⟩ := Model.equiv_iff.mp (H.project_eq.mp he)
    obtain ⟨b,hb,hb'⟩ := hπ.lattice a ha
    refine ⟨G.mul v (G.inv (G.mul u b)),?_,?_⟩
    · rw [π.mul,π.inv,π.mul,hb',ha',H.mul_inv]
    · rw [G.project_eq.mpr (G.equiv_mul hb u),G.leftAction_project,G.inv_mul_cancel_right]
  · rintro ⟨z,hz,he⟩
    rw [← he,hπ.induced_action,hz,induced_project,H.leftAction_project,H.zero_mul]

theorem descend (f : G.Readout)
    (hinv : ∀ z, π.toFun z = 0 → ∀ x, f (G.leftAction z x) = f x) :
    ∃ g : H.Readout, ∀ x, g (hπ.induced x) = f x := by
  let g := fun y => f (Function.surjInv hπ.onto_induced y)
  have he (x) : g (hπ.induced x) = f x := by
    obtain ⟨z,hz,he⟩ := (hπ.fibre_iff x (Function.surjInv hπ.onto_induced (hπ.induced x))).mp
      (Function.surjInv_eq hπ.onto_induced _).symm
    rw [show g (hπ.induced x) = f (G.leftAction z x) from congrArg f he.symm,hinv z hz]
  have hc : Continuous g := by
    rw [hπ.quotient_map.continuous_iff,show g ∘ hπ.induced = f from funext he]
    exact f.continuous
  exact ⟨⟨g,hc⟩,he⟩

#print axioms fibre_iff
#print axioms descend
end Model.Strict
end Cyclic.Orders.Nil
end
