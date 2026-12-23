import OrdersQuotDefs
import SharpShortCharacters

/-! Central torus actions, their Fourier projections, and independent edge
translations on the vertices of a cube. -/
noncomputable section
namespace Cyclic.Orders.Nil
open MeasureTheory UnitAddTorus Finset
open Cyclic.Sharp (Torus Z haar coeff_integral)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {a d t : ℕ}

structure Central (G : Model d) (t : ℕ) where
  act : Torus t → G.Space → G.Space
  cont : Continuous (Function.uncurry act)
  zero : ∀ y, act 0 y = y
  add : ∀ z u y, act (z+u) y = act z (act u y)
  commute : ∀ z x y, act z (G.leftAction x y) = G.leftAction x (act z y)
  preserving : ∀ z, MeasurePreserving (act z) G.haar G.haar

abbrev EdgeNoise (a t : ℕ) := Fin a → Vertex a → Torus t
abbrev vertexHaar (a t : ℕ) := Measure.pi (fun _ : Vertex a => haar t)
abbrev edgeHaar (a t : ℕ) := Measure.pi (fun _ : Fin a => vertexHaar a t)

/-- Only the value indexed by the lower endpoint of each edge is used. -/
def mask (z : EdgeNoise a t) (w : Vertex a) : Torus t :=
  ∑ i : Fin a, z i (w.erase i)

lemma mask_continuous (w : Vertex a) : Continuous fun z : EdgeNoise a t => mask z w :=
  continuous_finsetSum _ fun i _ => (continuous_apply _).comp (continuous_apply i)

namespace Central
variable {G : Model d} (A : Central G t)

lemma continuous_act {X : Type} [TopologicalSpace X] {u : X → Torus t} {v : X → G.Space}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => A.act (u x) (v x)) :=
  A.cont.comp (hu.prodMk hv)

def mode (F : G.Readout) (χ : Z t) : G.Readout where
  toFun x := mFourierCoeff (fun z => F (A.act z x)) χ
  continuous_toFun := by
    have h : Continuous (Function.uncurry
        (fun x z => mFourier (-χ) z * F (A.act z x))) :=
      ((mFourier (-χ)).continuous.comp continuous_snd).mul
        (F.continuous.comp (A.continuous_act continuous_snd continuous_fst))
    simpa only [Measure.restrict_univ,coeff_integral] using!
      continuous_parametric_integral_of_continuous (μ := haar t) h isCompact_univ

theorem mode_apply (F : G.Readout) (χ : Z t) (x : G.Space) :
    A.mode F χ x = mFourierCoeff (fun z => F (A.act z x)) χ := rfl

def edgeMean (a : ℕ) (F : G.Readout) :=
  ∫ z : EdgeNoise a t, G.mixed a (fun w x => F (A.act (mask z w) x)) ∂edgeHaar a t

end Central
#print axioms Central.mode
end Cyclic.Orders.Nil
end
