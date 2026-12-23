import OrdersChoiceBudget

/-! All charts in this step are the ones chosen on the input
domain or in the simultaneous partner selection. The finite
parameter space is fixed before any of the shifts. -/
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
open Menu.Plane (width factor)
namespace Scale
variable {b t A G W J H M x : ℕ}


variable {p d l K : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]

set_option maxHeartbeats 1200000 in
theorem pack (hH : 1 ≤ H) (hM : H ≤ M)
    (hp : rangeD A W x H M < p) (hp' : 2^(A*H+3+1) ≤ p)
    {D E F₀ : Point (ZMod p) → Prop} {F : Point (ZMod p) → V}
    (P : Private (A*H) (A*M) F₀ F)
    (U : Seed p (rangeD A W x H M) (sizeD A W x M) →
      Point (ZMod p) → Fin d → V)
    (hu : ∀ σ z, P.Valid z (W*H) (A*H+3+2) (G*H) H σ (U σ z) (8*H))
    (v : Fin x → Point (ZMod p))
    (R S T : Fin x → ZMod p → ZMod p → V)
    (ref : ReferenceData (A*H) (A*M) l E
      (fun a b i => R i a b) (fun a b i => S i a b) (fun a b i => T i a b))
    (hdec : ∀ i, Decomposition E F (v i) (R i) (S i) (T i))
    (hshift : ∀ z, E z → ∀ i, F₀ z ∧ F₀ (z+v i))
    (hE : ∀ z, E z → D z)
    (r : Seed p (rangeD A W x H M) (sizeD A W x M) → ℕ)
    (Y : ∀ σ, Fin (r σ) → V) (hr : ∀ σ, r σ ≤ K)
    (hc : ∀ z, E z → 4/5 ≤ pr (fun σ =>
      Included (fun i => U σ (z+v i)) (Y σ) (cap A W G x*H) H)) :
    Nonempty (Return H (A*M) (A*H) l (W*H) (G*H) x K D F) := by
  let B : Board p V (rangeD A W x H M) (sizeD A W x M) :=
    ⟨A*H,A*M,l,x,W*H,H,G*H,d,8*H,F₀,E,F,v,
      (fun a b i => R i a b),(fun a b i => S i a b),(fun a b i => T i a b),ref,P,U,
      hu,hp',fun z hz i => (hshift z hz i).2,fun z hz i => (hdec i).eq z hz⟩
  obtain ⟨Q,hQ⟩ := sampled (G:=G) (A:=A) (W:=W) (x:=x) B hH hM hp
    rfl rfl rfl rfl rfl r Y (fun z hz => hc z (B.live hz))
  exact ⟨⟨_,_,B,_,Q,hQ.trans_le (hr Q.σ),rfl,hE,rfl,rfl,rfl,rfl,rfl,rfl,
    cost_ok A W G x hH⟩⟩

#print axioms pack
end Scale
end Cyclic.Orders.Joint.Response
end
