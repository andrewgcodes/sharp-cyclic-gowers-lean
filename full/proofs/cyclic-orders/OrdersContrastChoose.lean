import OrdersContrastSlices

/-! Use a single color on each dense plane. The output
domain is a subset of the given triple domain, so all prior
identities survive subsequent applications. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts Freiman)
open NearFour.Slope (alt4 Quad)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Rectify (Long)
open Chart (Data marked)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m v b K C : ℕ} [NeZero p]
    {V E G : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {P : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r}


variable {π₀ : Vec d →+ G} {F : ZMod p → ZMod p → Coeff r →+ G}
    {D : ZMod p → ZMod p × ZMod p → Prop}

def projected (D : ZMod p × ZMod p → Prop) (s : ZMod p) := ∃ t, D (s,t)

set_option maxHeartbeats 2400000 in
theorem simultaneous (A : Data n K C Z)
    (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : 2^(12*(v+1+1))+1 ≤ K) (hn : 2^n ≤ K)
    (hp : eps v ≤ pr (fun z : ZMod p × ZMod p × ZMod p => D z.1 z.2))
    (hs : ∀ x s t, D x (s,t) → ∀ s' t', D x (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (h : ∀ x, transverse π₀ m (D x) A (F x))
    (hl : Long π₀ L) (hL : 2^(48*(v+1+1)+m+7) ≤ L)
    (hA : AffineAt (v+1+1) b p) (hd : r*d ≤ 2^(48*(v+1+1)))
    (cover : V →+ G) (hc : Function.Surjective cover) :
    let j := b+36*(v+1+1)
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^j ∧ ∃ S : ZMod p → ZMod p × ZMod p → Prop,
      (∀ x y, S x y → D x y) ∧
      eps (v+1+j+(b+(v+1+1)+(2*b+4))) ≤ pr (fun z : ZMod p × ZMod p × ZMod p => S z.1 z.2) ∧
      ∀ x u, Quad (projected (S x)) u →
        Close (bundle π₀ A.weight) (2^(36*(v+1+1)+m+4+b+2))
          (alt4 (fun s => q • A.pack (F x s)) u) := by
  intro j
  let Q := fun (x : ZMod p) (q : ℕ) (S : ZMod p × ZMod p → Prop) =>
    ∀ u, Quad (projected S) u → Close (bundle π₀ A.weight) (2^(36*(v+1+1)+m+4+b+2))
      (alt4 (fun s => q • A.pack (F x s)) u)
  have hh (x) (hx : eps (v+1) ≤ pr (D x)) :
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^j ∧ ∃ S, (∀ y, S y → D x y) ∧
        eps (b+(v+1+1)+(2*b+4)) ≤ pr S ∧ Q x q S := by
    obtain ⟨T,q,hT,hq,hq',hg⟩ := colored A hK hC hr hB hn hx (hs x) (h x) hl hL hA hd cover hc
    refine ⟨q,hq,hq',_,fun _ h => h.1,hT,fun u hu => hg u ?_⟩
    exact Response.Alternating.weaken hu (by rintro t ⟨y,_,hy⟩;exact hy)
  obtain ⟨q,hq,hq',S,hs',hS,he⟩ := freeze_planes D Q hp hh
  refine ⟨q,hq,hq',S,hs',hS,fun x u hu => ?_⟩
  obtain ⟨t,ht⟩ := hu.1
  exact he x ⟨(_,t),ht⟩ u hu

#print axioms simultaneous
end Cyclic.Orders.Joint.Scale
end
