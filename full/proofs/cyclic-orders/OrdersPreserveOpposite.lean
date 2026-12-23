import OrdersPreserveRemove

/-! Transport the fitted slopes back to their original
entry order. The multiplier is fixed across every parallel
slice that survives. -/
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

open Response (Point)
open Response.Return.Anchored.Plan.Packet (location point locate)
open Response.TripleSlope (entry companion Law)
open Response.Refine (Frame Good)
variable {i j l : Fin 3} {D : Point (ZMod p) → Prop} {g : Point (ZMod p) → G}
    (T : Frame p i j l)

variable {B : ZMod p × ZMod p → Coeff r →+ G}
    {b : ZMod p × ZMod p → Coeff r → G}

set_option maxHeartbeats 4000000 in
theorem opposite (T : Frame p i j l) (hz : Lifts n Z) (hst : StableGrid n Z)
    (hC : (laterBase w)^7 ≤ C) (hw : 2*(v+1+4*n)+3 ≤ w)
    (h₀ : Given π m D A g i B b) (h₁ : GoodAt π m D A g j frozen)
    (hp : eps v ≤ pr D) (hs : Good Z n D i)
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Rectify.Long π L) (hL : 2^(2000000*w+m+100) ≤ L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^den w ∧ ∃ S : Point (ZMod p) → Prop,
      (∀ z, S z → D z) ∧ eps (loss v w n) ≤ pr S ∧
      GoodAt π (errorCost w (v+1) n m) S A (fun z => q • removeSlope A g i B z) j frozen := by
  obtain ⟨q,hq,hq',S,hS,hμ,he⟩ := all_planes A hz hst hC hw
    (along A T h₀) (slices A T h₁) (hp.trans_eq (T.measure D).symm)
    (T.stable hs) hdiv hl hL
  obtain ⟨hs',hp',ht⟩ := T.recover hS hμ
  refine ⟨q,hq,hq',_,hs',hp',restore A T ?_⟩
  intro z
  rw [ht,drop_eq]
  exact he z

#print axioms opposite
end Cyclic.Orders.Joint.Preserve
end
