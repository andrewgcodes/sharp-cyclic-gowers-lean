import OrdersGowersHaarShift
import OrdersGowersHaarMarginal
import OrdersPartnersAverageDefs

/-! The joint law is invariant under independent left translations
and is supported on pairs in one displacement orbit. This statement
does not use normality of the integer lattice. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory Finset Filter
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d : ℕ} (G : Model d)


variable (i : Fin (a+1))

lemma shift_zero (x : G.Space) : G.leftAction 0 x = x :=
  one_smul G.Point x

lemma move_measurable (g : G.displacements i) : Measurable (G.move i g) :=
  ((G.move_continuous i).comp (continuous_const.prodMk continuous_id)).measurable

lemma faceLaw_right (g : G.displacements i) :
    MeasurePreserving (fun p => (p.1,G.move i g p.2)) (G.faceLaw i) (G.faceLaw i) := by
  refine equivariant_map (G.cutFaces_preserving i).measurable
    (G.haarCubes_invariant (a+1) (G.realChart_cube g.val))
    (measurable_fst.prodMk ((G.move_measurable i g).comp measurable_snd)) ?_
  intro x
  apply Prod.ext
  · funext w
    change x (lower i w) = G.leftAction (G.realChart g.val (lower i w)) (x (lower i w))
    rw [g.property w,G.shift_zero]
  · rfl

lemma faceLaw_left (g : G.displacements i) :
    MeasurePreserving (fun p => (G.move i g p.1,p.2)) (G.faceLaw i) (G.faceLaw i) := by
  obtain ⟨c,hc,hl,hu⟩ := G.left_side_cube i g
  refine equivariant_map (G.cutFaces_preserving i).measurable
    (G.haarCubes_invariant (a+1) hc)
    (((G.move_measurable i g).comp measurable_fst).prodMk measurable_snd) ?_
  intro x
  apply Prod.ext
  · funext w
    change G.leftAction (G.displacement i g w) (x (lower i w)) =
      G.leftAction (c (lower i w)) (x (lower i w))
    rw [hl]
  · funext w
    change x (upper i w) = G.leftAction (c (upper i w)) (x (upper i w))
    rw [hu,G.shift_zero]

lemma faceLaw_orbit :
    ∀ᵐ p ∂G.faceLaw i, ∃ g, G.move i g p.1 = p.2 := by
  filter_upwards [G.ae_faceLaw i] with p hp
  obtain ⟨x,⟨c,hc,hx⟩,rfl⟩ := hp
  obtain ⟨g,hg⟩ := G.displacement_exists i _ (G.shift_faces i hc)
  refine ⟨g,?_⟩
  funext w
  change G.leftAction (G.displacement i g w) (x (lower i w)) = x (upper i w)
  rw [← hx,← hx,hg,G.leftAction_project,G.inv_mul_cancel_right]

theorem faces : FaceLaw (G.haarCubes a) (G.faceLaw i) (G.move i) where
  cont := G.move_continuous i
  mul := G.move_mul i
  fst := G.faceLaw_fst i
  snd := G.faceLaw_snd i
  left := G.faceLaw_left i
  right := G.faceLaw_right i
  orbit := G.faceLaw_orbit i

#print axioms faces

end Cyclic.Orders.Nil.Model
end
