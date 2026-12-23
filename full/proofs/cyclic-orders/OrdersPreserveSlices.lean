import OrdersPreserveCoarse

/-! Apply the comparison to each dense plane. One
multiplier is selected for the entire family, including
when the opposite direction was already peeled. -/
noncomputable section
namespace Cyclic.Orders.Joint.Preserve
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts StableGrid)
open NearFour.ShortGrid (Coeff)
open NearFour.Metric (Close)
open Joint.Scale (Row Coarse remove swapSet enlarge enlargeCost residualCost secondCost)
open Joint.Chart (Data)
open Joint.Chart.Data (laterBase)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m K C v w : ℕ} [NeZero p] {Z : ZMod p → Vec r}
    {G : Type} [AddCommGroup G] {π : Vec d →+ G} {L : ℝ}
    {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
    {F Y : ZMod p → Coeff r →+ G} {U V : ZMod p → Coeff r → G}
    (A : Data n K C Z) {frozen : Prop}

variable {D : ZMod p → ZMod p × ZMod p → Prop}
    {g : ZMod p → ZMod p → ZMod p → G}
    {B : ZMod p → ZMod p → Coeff r →+ G}
    {b : ZMod p → ZMod p → Coeff r → G}

def loss (v w n : ℕ) := v+1+den w+retained w (v+1) n

set_option maxHeartbeats 3400000 in
theorem all_planes (hz : Lifts n Z) (hst : StableGrid n Z)
    (hC : (laterBase w)^7 ≤ C) (hw : 2*(v+1+4*n)+3 ≤ w)
    (h₀ : ∀ z, Row π m (D z) (g z) A.fine A.coarse (B z) (b z))
    (h₁ : ∀ z, transverse π m (D z) (g z) A frozen)
    (hp : eps v ≤ pr (fun z : ZMod p × ZMod p × ZMod p => D z.1 z.2))
    (hs : ∀ z s t, D z (s,t) → ∀ s' t', D z (s',t') → ∀ w, NearFour.Realizes Z (t-t') w →
      ‖w‖ ≤ eps n → Z t-Z t'=w)
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Rectify.Long π L) (hL : 2^(2000000*w+m+100) ≤ L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^den w ∧ ∃ S : ZMod p → ZMod p × ZMod p → Prop,
      (∀ z a, S z a → D z a) ∧
      eps (loss v w n) ≤ pr (fun z : ZMod p × ZMod p × ZMod p => S z.1 z.2) ∧
      ∀ z, transverse π (errorCost w (v+1) n m) (S z)
        (fun s t => q • remove (g z) (B z) A.fine s t) A frozen := by
  let C₀ := fun z q P => transverse π (errorCost w (v+1) n m) P
    (fun s t => (q:ℕ) • remove (g z) (B z) A.fine s t) A frozen
  obtain ⟨q,hq,hq',S,hS,hμ,he⟩ := Joint.Scale.freeze_planes D C₀ hp
    (m:=den w) (b:=retained w (v+1) n)
    (fun z hx => move A hz hst hC hw (h₀ z) (h₁ z) hx (hs z) hdiv hl hL)
  refine ⟨q,hq,hq',S,hS,hμ,fun z => ?_⟩
  by_cases h : ∃ y, S z y
  · exact he z h
  rw [transverse]
  split
  · exact fun t s _ h₁ => (h ⟨(s,t),h₁⟩).elim
  exact ⟨0,0,fun t s h₁ => (h ⟨(s,t),h₁⟩).elim⟩

#print axioms all_planes
end Cyclic.Orders.Joint.Preserve
end
