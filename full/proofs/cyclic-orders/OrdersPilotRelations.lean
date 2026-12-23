import OrdersPilotReferences
import OrdersProbeCount

/-! Select two actual occupied reference triples. Once fixed,
each reference difference works on the whole subgroup generated
by the corresponding admissible relations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Probe (Net tolerance allRelations allCorners incidences)
namespace Board.Chosen.Clocks
variable {p u h r l k : ℕ} [Fact (Nat.Prime p)] {B : Board p ℝ u h}
  {Q : Chosen B r l} {W : Submodule ℝ (Vec Q.d)} {X : Q.Clocks W k}
  {A J K t b : ℕ} {E : Point (ZMod p) → Prop}

def total (J t b : ℕ) := J*t^(b+1)+J*t^(b+1)

def bits (J K t b : ℕ) :=
  total J t b * (J*t^(2*b+1)+J*t^(2*b+1)+(probeCost K t b+1)+1)

set_option maxHeartbeats 1200000 in
theorem Both.relations (Y : X.Both A J K t b E)
    (hE : ∀ z, E z → Q.D z) (he : eps (K*t^b) ≤ pr E)
    (hp : 2^(probeCost K t b+1) ≤ p) (D : ℝ) (hD : 0 ≤ D)
    (hb : A*t^b+B.bits ≤ r) :
    let R := tolerance l (A*t^b) D
    ∃ a c : Point (ZMod p), eps (probeCost K t b) ≤ pr (allCorners E a c) ∧
      Q.D a ∧ Q.D c ∧ ∀ i, label i c - label i a ≠ 0 ∧
        Net Q.U W (total J t b*(R+R)) (bits J K t b)
          (allRelations Q i c a D (Y.S i) (A*t^b)) := by
  let R := tolerance l (A*t^b) D
  have hR : 0 ≤ R := by unfold R tolerance;positivity
  obtain ⟨a,c,hc,hh⟩ := Y.references he hp R hR
  obtain ⟨z,hz⟩ := Cube.pr_exists ((eps_pos _).trans_le hc)
  have hu : Q.D a := hE _ (incidences hz (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inl rfl)))
  have hv : Q.D c := hE _ (incidences hz (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    (Or.inr (Or.inr rfl)))
  exact ⟨a,c,hc,hu,hv,fun i => ⟨(hh i).1,
    Probe.subspace Q i c a hv hu hD hb _ (hh i).2⟩⟩

#print axioms Both.relations
end Board.Chosen.Clocks
end Cyclic.Orders.Joint.Response
end
