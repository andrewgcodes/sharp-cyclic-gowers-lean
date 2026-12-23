import OrdersDenomFactor
import OrdersDenomHaar
import OrdersCoordLayer

/-! Truncation at any filtration level, retaining the entire projected
lattice. The construction also covers step zero and empty layers. -/

noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d e : ℕ} (G : Model d)

open Module

def withStep (k : ℕ) (h : ∀ i, G.w i ≤ k) : Model d := { G with step := k, degree := h }

theorem withStep_step (k : ℕ) (h : ∀ i, G.w i ≤ k) : (G.withStep k h).step = k := rfl

theorem withStep_w (k : ℕ) (h : ∀ i, G.w i ≤ k) : (G.withStep k h).w = G.w := rfl

def toStep (k : ℕ) (h : ∀ i, G.w i ≤ k) : G.Hom (G.withStep k h) where
  toFun := id
  mul _ _ := rfl
  level _ _ hx := hx
  lattice _ hx := hx

theorem toStep_strict (k : ℕ) (h : ∀ i, G.w i ≤ k) : Strict (G.toStep k h) :=
  ⟨continuous_id,fun _ x hx => ⟨x,hx,rfl⟩,fun x hx => ⟨x,hx,rfl⟩⟩

def fromStep (k : ℕ) (h : ∀ i, G.w i ≤ k) : (G.withStep k h).Hom G where
  toFun := id
  mul _ _ := rfl
  level _ _ hx := hx
  lattice _ hx := hx

theorem fromStep_strict (k : ℕ) (h : ∀ i, G.w i ≤ k) : Strict (G.fromStep k h) :=
  ⟨continuous_id,fun _ x hx => ⟨x,hx,rfl⟩,fun x hx => ⟨x,hx,rfl⟩⟩

namespace Strict
variable {G} {H : Model e} {π : G.Hom H} (hπ : Strict π)

include hπ in
theorem degree_of_kills (k : ℕ) (hz : ∀ x, G.level (k+1) x → π.toFun x = 0) :
    ∀ i, H.w i ≤ k := by
  intro i
  by_contra! hi
  obtain ⟨x,hx,he⟩ := hπ.onto (k+1) (axis i 1) (H.level_mono hi (H.axis_level i 1))
  have he' := congrFun (he.symm.trans (hz x hx)) i
  rw [axis_self,Pi.zero_apply] at he'
  exact one_ne_zero he'

end Strict

theorem truncate_dim (k : ℕ) :
    ∃ (e : ℕ) (H : Model e), H.step = k ∧ e = finrank ℚ (VecQ d ⧸ G.layerQ (k+1)) ∧
      ∃ π : G.Hom H, Strict π ∧ ∀ x, π.toFun x = 0 ↔ G.level (k+1) x := by
  obtain ⟨m,J,_,hd,π,hπ,hker⟩ := G.factor _ (G.layerQ_ideal (k+1))
  have he (x) : π.toFun x = 0 ↔ G.level (k+1) x :=
    (hker x).trans (G.log_mem_layerQ _ _)
  have hj := hπ.degree_of_kills k (fun x => (he x).mpr)
  let p : G.Hom (J.withStep k hj) := ⟨π.toFun,π.mul,π.level,π.lattice⟩
  exact ⟨m,J.withStep k hj,rfl,hd,p,⟨hπ.cont,hπ.onto,hπ.lattice⟩,he⟩

theorem truncate (k : ℕ) :
    ∃ (e : ℕ) (H : Model e), H.step = k ∧
      ∃ π : G.Hom H, Strict π ∧ ∀ x, π.toFun x = 0 ↔ G.level (k+1) x := by
  obtain ⟨m,J,hs,_,hp⟩ := G.truncate_dim k
  exact ⟨m,J,hs,hp⟩

theorem truncate_readout (k : ℕ) (f : G.Readout)
    (hf : ∀ z, G.level (k+1) z → ∀ x, f (G.leftAction z x) = f x) :
    ∃ (e : ℕ) (H : Model e), H.step = k ∧
      ∃ (π : G.Hom H) (hπ : Strict π), (∀ x, π.toFun x = 0 ↔ G.level (k+1) x) ∧
        ∃ g : H.Readout, (∀ x, g (hπ.induced x) = f x) ∧
          ∀ a, G.meanCube a f = H.meanCube a g := by
  obtain ⟨m,J,hs,π,hπ,hker⟩ := G.truncate k
  obtain ⟨g,hg⟩ := hπ.descend f (fun z hz => hf z ((hker z).mp hz))
  refine ⟨m,J,hs,π,hπ,hker,g,hg,fun a => ?_⟩
  rw [← hπ.meanCube_pull a g g.continuous.measurable,show g ∘ hπ.induced = f from funext hg]

#print axioms toStep_strict
#print axioms truncate
#print axioms truncate_readout
end Cyclic.Orders.Nil.Model
end
