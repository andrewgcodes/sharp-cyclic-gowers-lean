import SharpGowersClockReduce
import SharpGowersObstructionProduct

/-! The interleaved cycle has the required clock via its second
projection. No bound is needed on the dimension of the suspension. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction.Joining
open Coord Balance Vertical MeasureTheory Finset
open Control.Period (H)
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {a d e r p : ℕ} {G : Model d} {K : Model a} {J : Model e}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p}
variable {F : Regular.Readout (model r)} {B : Regular.Readout (H J)} {ε : ℝ}
variable {π : G.Hom (model r)} {ψ : G.Hom (H J)}


theorem clock_product (h : clockUniform u F B ε (Entry.joint (productList (model r) (H J)))) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ j : Cycle (H J) p, Ticking J j →
      ‖𝔼 x, F ((model r).project ((u p).rep x)) * conj (B ((H J).project (j.rep x)))‖ ≤ ε := by
  obtain ⟨P,hP⟩ := h (component (model r) (H J) false) (component (model r) (H J) true)
    (component_continuous _ _ false) (component_continuous _ _ true)
  refine ⟨P,?_⟩
  intro p _ hp ht j hj
  let g := Entry.combine (productList (model r) (H J)) (pairCycles (u p) j)
  have hr : Represents (component (model r) (H J) true) g j := component_represents (u p) j true
  have hs (x : ZMod p) :
      (H J).project ((component (model r) (H J) true).toFun (g.rep x)) = (H J).project (j.rep x) :=
    (H J).project_eq.mpr (hr x.val)
  have hh := hP p hp ht g (Represents.onTick hr hj) (component_represents (u p) j false)
  simpa only [hs] using hh

#print axioms clock_product

end Cyclic.Sharp.Obstruction.Joining
end
