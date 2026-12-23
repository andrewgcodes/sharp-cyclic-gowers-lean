import SharpGowersObstructionDefs
import SharpBalanceMenu

/-! Realizing a prescribed pair of cycles on one interleaved product.
Only the model fields of the menu entries are used by the product. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction.Joining
open Coord Balance Vertical MeasureTheory Finset
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {a d e r p : ℕ} {G : Model d} {H : Model a} {J : Model e}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p}
variable {F : Regular.Readout (model r)} {B : Regular.Readout J} {ε : ℝ}


def productList (G : Model d) (J : Model e) : Bool → Entry
  | false => ⟨d,G,0,fun _ => by simp⟩
  | true => ⟨e,J,0,fun _ => by simp⟩

def component (G : Model d) (J : Model e) (i : Bool) :
    (Entry.joint (productList G J)).Hom (productList G J i).model :=
  Interleaved.projection (fun j => (productList G J j).model) i

lemma component_continuous (G : Model d) (J : Model e) (i : Bool) :
    Continuous (component G J i).toFun := continuous_pi fun _ => continuous_apply _

def pairCycles (g : Cycle G p) (j : Cycle J p) :
    ∀ i, Cycle (productList G J i).model p
  | false => g
  | true => j

lemma component_represents (g : Cycle G p) (j : Cycle J p) (i : Bool) :
    Represents (component G J i) (Entry.combine (productList G J) (pairCycles g j))
      (pairCycles g j i) := by
  intro n
  change (productList G J i).model.EquivMod
    (Interleaved.read (fun j => (productList G J j).model)
      (Interleaved.pack (fun j => (productList G J j).model) (fun b => (pairCycles g j b).path n)) i)
    ((pairCycles g j i).path n)
  rw [Interleaved.read_pack]

lemma from_product (h : uniform u F B ε (Entry.joint (productList (model r) J))) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ j : Cycle J p,
      ‖𝔼 x, F ((model r).project ((u p).rep x)) * conj (B (J.project (j.rep x)))‖ ≤ ε := by
  obtain ⟨P,hP⟩ := h (component (model r) J false) (component (model r) J true)
    (component_continuous _ _ false) (component_continuous _ _ true)
  refine ⟨P,?_⟩
  intro p _ hp ht j
  let g := Entry.combine (productList (model r) J) (pairCycles (u p) j)
  have hs (x : ZMod p) :
      J.project ((component (model r) J true).toFun (g.rep x)) = J.project (j.rep x) :=
    J.project_eq.mpr (component_represents (u p) j true x.val)
  have hh := hP p hp ht g (component_represents (u p) j false)
  simpa only [hs] using hh

#print axioms from_product

end Cyclic.Sharp.Obstruction.Joining
end
