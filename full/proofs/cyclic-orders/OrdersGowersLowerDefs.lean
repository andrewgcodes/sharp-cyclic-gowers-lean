import OrdersPartnersLowerDefs
import OrdersGowersLowerHorizontal
import OrdersDenomHaarMap

/-! Simultaneous representations of a free cycle and a competitor.
Only the images of the cycles on the two quotient spaces are fixed. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower.Joining
open Balance Sharp.Vertical MeasureTheory Finset
open Sharp (Z)
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
variable {a d e m r p : ℕ} {G : Model d} {H : Model a} {J : Model e}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model m r) p}
variable {F : (model m r).Readout} {B : J.Readout} {ε : ℝ}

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

def bound (u : ∀ p : ℕ, [NeZero p] → Cycle (model m r) p)
    (F : (model m r).Readout) (B : J.Readout) (ε : ℝ)
    (π : G.Hom (model m r)) (ψ : G.Hom J) [NeZero p] (g : Cycle G p) : Prop :=
  Represents π g (u p) →
    ‖𝔼 x, F ((model m r).project ((u p).rep x)) * conj (B (J.project (ψ.toFun (g.rep x))))‖ ≤ ε

def uniform (u : ∀ p : ℕ, [NeZero p] → Cycle (model m r) p)
    (F : (model m r).Readout) (B : J.Readout) (ε : ℝ) (G : Model d) :=
  ∀ (π : G.Hom (model m r)) (ψ : G.Hom J), Continuous π.toFun → Continuous ψ.toFun →
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p,
      bound u F B ε π ψ g

def mixed (F : (model m r).Readout) (B : J.Readout)
    {π : G.Hom (model m r)} {ψ : G.Hom J} (hπ : Continuous π.toFun)
    (hψ : Continuous ψ.toFun) : G.Readout where
  toFun y := F (π.induced y) * conj (B (ψ.induced y))
  continuous_toFun := (F.continuous.comp (π.continuous_induced hπ)).mul
    (Complex.continuous_conj.comp (B.continuous.comp (ψ.continuous_induced hψ)))

lemma mixed_project {π : G.Hom (model m r)} {ψ : G.Hom J} (hπ : Continuous π.toFun)
    (hψ : Continuous ψ.toFun) (x : Vec d) :
    mixed F B hπ hψ (G.project x) =
      F ((model m r).project (π.toFun x)) * conj (B (J.project (ψ.toFun x))) := rfl

lemma mixed_bound {π : G.Hom (model m r)} {ψ : G.Hom J} {hπ : Continuous π.toFun}
    {hψ : Continuous ψ.toFun} [NeZero p] {g : Cycle G p} (h : ‖g.mean (mixed F B hπ hψ)‖ ≤ ε) :
    bound u F B ε π ψ g := by
  intro hπg
  have he (x : ZMod p) : mixed F B hπ hψ (G.project (g.rep x)) =
      F ((model m r).project ((u p).rep x)) * conj (B (J.project (ψ.toFun (g.rep x)))) := by
    rw [mixed_project,Cycle.rep,(model m r).project_eq.mpr (hπg x.val)]
    rfl
  simpa only [Cycle.mean,he] using h

#print axioms mixed_bound

end Cyclic.Orders.Nil.Lower.Joining
end
