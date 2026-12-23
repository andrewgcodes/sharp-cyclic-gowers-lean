import OrdersDenomHaarMap

/-! Haar cube averages of pullbacks. The result for strict quotients
is a specialization of the same identity for arbitrary covers. -/

noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d e : ℕ} {G : Model d} {H : Model e}

namespace Hom
variable (π : G.Hom H) (hc : Continuous π.toFun)
  (hs : ∀ n x, H.level n x → ∃ y, G.level n y ∧ π.toFun y = x)

include hc hs

theorem mixed_pull (a : ℕ) (f : Vertex a → H.Space → ℂ)
    (hf : ∀ w, Measurable (f w)) :
    G.mixed a (fun w => f w ∘ π.induced) = H.mixed a f := by
  have h := π.cubes_preserving hc hs a
  have hm : Measurable (H.productAt f) := by
    apply Finset.measurable_fun_prod
    intro w _
    unfold Gowers.twist
    split
    · exact (hf w).comp (measurable_pi_apply _)
    · exact Complex.continuous_conj.measurable.comp ((hf w).comp (measurable_pi_apply _))
  unfold mixed
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

theorem meanCube_pull (a : ℕ) (f : H.Space → ℂ) (hf : Measurable f) :
    G.meanCube a (f ∘ π.induced) = H.meanCube a f :=
  π.mixed_pull hc hs a (fun _ => f) (fun _ => hf)

theorem pairing_pull (f g : H.Space → ℂ) (hf : Measurable f) (hg : Measurable g) :
    G.pairing (f ∘ π.induced) (g ∘ π.induced) = H.pairing f g := by
  have h := π.preserving hc hs
  have hm : Measurable fun y => f y * conj (g y) :=
    hf.mul (Complex.continuous_conj.measurable.comp hg)
  unfold pairing
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

end Hom

namespace Strict
variable {π : G.Hom H} (hπ : Strict π)

theorem induced_eq : hπ.induced = π.induced := rfl

theorem preserving : MeasurePreserving hπ.induced G.haar H.haar :=
  π.preserving hπ.cont hπ.onto

theorem cubes_preserving (a : ℕ) :
    MeasurePreserving (fun q : Vertex a → G.Space => hπ.induced ∘ q)
      (G.haarCubes a) (H.haarCubes a) :=
  π.cubes_preserving hπ.cont hπ.onto a

theorem mixed_pull (a : ℕ) (f : Vertex a → H.Space → ℂ) (hf : ∀ w, Measurable (f w)) :
    G.mixed a (fun w => f w ∘ hπ.induced) = H.mixed a f :=
  π.mixed_pull hπ.cont hπ.onto a f hf

theorem meanCube_pull (a : ℕ) (f : H.Space → ℂ) (hf : Measurable f) :
    G.meanCube a (f ∘ hπ.induced) = H.meanCube a f :=
  π.meanCube_pull hπ.cont hπ.onto a f hf

theorem pairing_pull (f g : H.Space → ℂ) (hf : Measurable f) (hg : Measurable g) :
    G.pairing (f ∘ hπ.induced) (g ∘ hπ.induced) = H.pairing f g :=
  π.pairing_pull hπ.cont hπ.onto f g hf hg

end Strict

#print axioms Hom.meanCube_pull
#print axioms Strict.preserving
#print axioms Strict.cubes_preserving
#print axioms Strict.meanCube_pull
#print axioms Strict.pairing_pull
end Cyclic.Orders.Nil.Model
end
