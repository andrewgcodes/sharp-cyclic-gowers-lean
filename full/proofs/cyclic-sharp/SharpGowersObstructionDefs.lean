import SharpObstructionDefs
import SharpControlProjectionPull

/-! Simultaneous representations of a free cycle and a competitor.
Only the images of the cycles on the two quotient spaces are fixed. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction.Joining
open Coord Balance Vertical MeasureTheory Finset
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {a d e r p : ℕ} {G : Model d} {H : Model a} {J : Model e}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p}
variable {F : Regular.Readout (model r)} {B : Regular.Readout J} {ε : ℝ}

def compose (π : G.Hom J) (ρ : H.Hom G) : H.Hom J where
  toFun := π.toFun ∘ ρ.toFun
  mul x y := by rw [Function.comp_apply,ρ.mul,π.mul]; rfl
  level w x hx := π.level w _ (ρ.level w x hx)
  lattice x hx := π.lattice _ (ρ.lattice x hx)

def Represents (π : G.Hom J) (g : Cycle G p) (h : Cycle J p) : Prop :=
  ∀ n, J.EquivMod (π.toFun (g.path n)) (h.path n)

lemma Represents.down {π : G.Hom J} {g : Cycle G p} {h : Cycle J p} (hs : Represents π g h)
    {ρ : H.Hom G} {g' : Cycle H p} (he : ∀ n, G.EquivMod (g.path n) (ρ.toFun (g'.path n))) :
    Represents (compose π ρ) g' h := fun n => (π.equiv (he n)).symm.trans (hs n)

def bound (u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p)
    (F : Regular.Readout (model r)) (B : Regular.Readout J) (ε : ℝ)
    (π : G.Hom (model r)) (ψ : G.Hom J) [NeZero p] (g : Cycle G p) : Prop :=
  Represents π g (u p) →
    ‖𝔼 x, F ((model r).project ((u p).rep x)) * conj (B (J.project (ψ.toFun (g.rep x))))‖ ≤ ε

def uniform (u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p)
    (F : Regular.Readout (model r)) (B : Regular.Readout J) (ε : ℝ) (G : Model d) :=
  ∀ (π : G.Hom (model r)) (ψ : G.Hom J), Continuous π.toFun → Continuous ψ.toFun →
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p,
      bound u F B ε π ψ g

def mixed (F : Regular.Readout (model r)) (B : Regular.Readout J)
    {π : G.Hom (model r)} {ψ : G.Hom J} (hπ : Continuous π.toFun)
    (hψ : Continuous ψ.toFun) : Regular.Readout G where
  toFun y := F (Transfer.quotientMap π y) * conj (B (Transfer.quotientMap ψ y))
  continuous_toFun := (F.continuous.comp (Transfer.quotientMap_continuous hπ)).mul
    (Complex.continuous_conj.comp (B.continuous.comp (Transfer.quotientMap_continuous hψ)))

lemma mixed_project {π : G.Hom (model r)} {ψ : G.Hom J} (hπ : Continuous π.toFun)
    (hψ : Continuous ψ.toFun) (x : Vec d) :
    mixed F B hπ hψ (G.project x) =
      F ((model r).project (π.toFun x)) * conj (B (J.project (ψ.toFun x))) := rfl

lemma mixed_bound {π : G.Hom (model r)} {ψ : G.Hom J} {hπ : Continuous π.toFun}
    {hψ : Continuous ψ.toFun} [NeZero p] {g : Cycle G p} (h : ‖g.mean (mixed F B hπ hψ)‖ ≤ ε) :
    bound u F B ε π ψ g := by
  intro hπg
  have he (x : ZMod p) : mixed F B hπ hψ (G.project (g.rep x)) =
      F ((model r).project ((u p).rep x)) * conj (B (J.project (ψ.toFun (g.rep x)))) := by
    rw [mixed_project,Cycle.rep,(model r).project_eq.mpr (hπg x.val)]
    rfl
  simpa only [Cycle.mean,he] using h

#print axioms mixed_bound

end Cyclic.Sharp.Obstruction.Joining
end
