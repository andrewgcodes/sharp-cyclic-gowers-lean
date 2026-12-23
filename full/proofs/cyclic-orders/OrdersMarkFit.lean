import OrdersMarkSupport

/-! Select one colored piece per dense plane and pull
it back to the original ordering. This gives an estimate on
all line quadruples of the complementary projection. -/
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

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}
open Cyclic.Orders.Joint.Probe (allCorners incidences)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (Active missing)
open Cyclic.Orders.Joint.Pilot (Star)

open Cyclic.Orders.Joint.Activation (ListData)
open Cyclic.Orders.Joint.Catalogue (Lawful Fails)
variable {B s : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
   {π : E →+ G} {R : ℝ}
open NearFour.ShortGrid (Coeff)
open NearFour.Slope (Gap)
variable {r u v C N P : ℕ} {X : ZMod p → Vec d} {L : ℝ}


namespace Plan
variable {Y}
open Cyclic.Orders.Joint.Scale (paired density pairCost pairError AffineAt Budget
    remaining cutoffBits metricBits totalBits errorBits secondCost)
variable {m₁ m₂ l₀ i₀ : ℕ}
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
variable {v' P' N' : ℕ} (Q : Y.Plan u v P N r ((2:ℝ)^l₀))
open Align (Includes Clock)
variable {Q} {e : ℕ} {T : Joint.Chart.Data u (2^N) C Q.visible.X} (M : Q.Tables e T)
open Denom.Exact (ev)
open Joint.Activation (outer)
variable {M} {m' K' C' g' : ℕ} {X' : ZMod p → Vec d}
  (F₀ : Fresh M X' m' K' C')
open Joint.Capacity (repeats)
variable {h : ℕ}

namespace Packet
open NearFour.Slope (alt4 Quad)
open NearFour.Anchor (realZ)
open Joint.Response.Alternating (Killed)
open TripleSlope (entry companion)

variable {i j l : Fin 3}

variable {F₀} {z x₀ x₁ : ZMod p} {q : Point (ZMod p)}
   {X₀ : ZMod p → ZMod p → Point (ZMod p)}
   (H₀ : Panel i j l z X₀)
variable {S : Axes} {a R₀ : ℕ} {P₀ : Packet M (g'+e) k}
    (U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)
    (W : Submodule ℝ (Vec U.d))

open Contrast (along)
open Joint.Scale (AffineAt bundle)
open Refine (Good Frame)
variable {D₀ : Point (ZMod p) → Prop} {B₀ : Slopes p d (Space U.B W)}

set_option maxHeartbeats 4000000 in
theorem corrected_fit (A₀ : Frame p i j l) (hc : Complete F₀ g' P₀) (n₀ : ℕ)
    (hi : i ∉ S) (hg : 3 ≤ g') (hD : ∀ z, D₀ z → M.S z)
    (hf : Separate3 D₀ F) (hz : ∀ t, Good X' m' D₀ t) (hR : 0 ≤ R)
    (hb : ∀ z, ∀ b ∈ S, ∀ t q, Quad (D₀ ∘ A₀.path z t) q →
      Close (step U.B W) R (along (subtracting F₀ B₀ b) (A₀.path z) q t))
    (hv : ConstantOn U W (step U.B W) h i F₀.basis.coarse
      (state U W n₀ (insert i S) B₀) D₀)
    {m₀ v₀ b₀ : ℕ} (hn : n₀*2^(24*a+6)+3*(R+R)+((2^h+2^h)+(2^h+2^h)) ≤ 2^(m₀+4))
    (hK : 2 ≤ K') (hC : K'^7 ≤ C') (hr : 1000*d ≤ K')
    (hB : 2^(12*(v₀+1+1))+1 ≤ K') (hn' : 2^m' ≤ K')
    (hp : eps v₀ ≤ pr D₀)
    (hl : Gap U.B W L) (hL : 2^(48*(v₀+1+1)+m₀+7) ≤ L)
    (hA : AffineAt (v₀+1+1) b₀ p) (hd : d*U.d ≤ 2^(48*(v₀+1+1))) :
    let j₀ := b₀+36*(v₀+1+1)
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^j₀ ∧ ∃ T : Point (ZMod p) → Prop,
      (∀ z, T z → D₀ z) ∧ eps (v₀+1+j₀+(b₀+(v₀+1+1)+(2*b₀+4))) ≤ pr T ∧
      ∀ z w, Quad (Joint.Scale.projected (A₀.slice T z)) w →
        Close (bundle (step U.B W) F₀.basis.weight) (2^(36*(v₀+1+1)+m₀+4+b₀+2))
          (alt4 (fun t => q • F₀.basis.pack (B₀ i (companion i (A₀.path z 0 t)))) w) := by
  intro j₀
  have hh := fun z => comparison (A₀.panel z) U W hc n₀ hi hg hD hf (hz j) hR (hb z) hv hn
  obtain ⟨hπ⟩ := Rectify.from_gap hl
  obtain ⟨q,hq,hq',P,hs,hμ,he⟩ := Joint.Scale.simultaneous F₀.basis hK hC hr hB hn'
    (hp.trans_eq (A₀.measure D₀).symm) (A₀.stable (hz i)) hh hπ hL hA hd
    (Drift.project U.B W) (QuotientAddGroup.mk'_surjective _)
  obtain ⟨hs',hμ',hr'⟩ := A₀.recover hs hμ
  exact ⟨q,hq,hq',_,hs',hμ',by rw [hr'];exact he⟩

#print axioms corrected_fit
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
