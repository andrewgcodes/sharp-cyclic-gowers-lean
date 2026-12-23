import OrdersContrastColor

/-! A single application of the metric lift on a plane
suffices. We retain every incidence in the colored slice and
obtain one common order for all its internal quadruples. -/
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


variable {π₀ : Vec d →+ G} {F : ZMod p → Coeff r →+ G}

def transverse (π₀ : Vec d →+ G) (m : ℕ) (P : ZMod p × ZMod p → Prop)
    (A : Data n K C Z) (F : ZMod p → Coeff r →+ G) :=
  ∀ q x y, points P q x → points P q y → A.coarse x = A.coarse y →
    Close π₀ (2^(m+4)) (alt4 F q (A.fine x) - alt4 F q (A.fine y))

set_option maxHeartbeats 2400000 in
theorem colored (A : Data n K C Z)
    (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : 2^(12*(v+1))+1 ≤ K) (hn : 2^n ≤ K)
    (hp : eps v ≤ pr P)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (h : transverse π₀ m P A F)
    (hl : Long π₀ L) (hL : 2^(48*(v+1)+m+7) ≤ L)
    (hA : AffineAt (v+1) b p) (hd : r*d ≤ 2^(48*(v+1)))
    (cover : V →+ G) (hc : Function.Surjective cover) :
    ∃ (T : ZMod p → Prop) (q : ℕ), eps (b+(v+1)+(2*b+4)) ≤ pr (fun z => P z ∧ T z.1) ∧
      1 ≤ q ∧ q ≤ 2^(b+36*(v+1)) ∧ ∀ u, Quad T u →
        Close (bundle π₀ A.weight) (2^(36*(v+1)+m+4+b+2))
          (alt4 (fun s => q • A.pack (F s)) u) := by
  obtain ⟨S,q,l,Y,c,W,hS,hq,hq',hY,hf⟩ :=
    contrast_measured A hK hC hr hB hn hp hs (F:=F) h hl hL hA hd _ (onto _ hc)
  obtain ⟨T,hT,ht⟩ := color_on hS hY _ c W hf
  exact ⟨T,q,hT,hq,hq',ht⟩

#print axioms colored
end Cyclic.Orders.Joint.Scale
end
