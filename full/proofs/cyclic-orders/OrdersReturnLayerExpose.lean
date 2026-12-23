import OrdersReturnLayerBounded

/-! After charging the real top radius, only the
popular domain and its one sheet remain. In particular the
domain lies inside the original graph. -/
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
open Rate (density errorAt Available)
variable {v₀ m₀ a₀ T₀ c₀ R₀ : ℕ}
  {F₁ : Fresh M X' m' (2^T₀) (2^c₀)} {P₀ : Packet M (g'+e) k}
  {U : Padded.Model (Piece.mixed F₁ P₀.letter) (fun i => (P₀.letter i).sym.out) a₀ R₀}
  {W : Submodule ℝ (Vec U.d)}

open Refine (Inside Chosen tags)
open Joint.Scale (bundle)
open Joint.Preserve (Fixed Laws)
open TripleSlope (entry companion)
open NearFour.Slope (alt4 Quad)
open MetricWord (Witness bundle_all productMap)
open Drift (project)
open Joint.Scale (evaluate)
open NearFour.Slope (read)
variable {a₁ w₁ k₀ s₀ n₁ : ℕ} {F₂ : Slopes p d (Space U.B W)}
    {D' : Point (ZMod p) → Prop}
variable {l' : Fin 3 → ℕ} {a : ℕ}
  (R₁ : ∀ i, View F₁ U W D' F₂ i w₁ (l' i)) (q n₂ : ℕ)
  (V : Fin a → ℝ) (z : Point (Coeff d) → Fin a → ℤ)


set_option maxHeartbeats 3500000 in
theorem Decoded.expose {h₀ H₀ j₀ : ℕ}
    (h : Decoded U W v₀ m₀ k₀ s₀ w₁ a₁ (2^H₀))
    (hd : m' ≤ 2^j₀) (hr : R₀ ≤ 2^j₀)
    (hf : e + m' + 3*(c₀*9+2) + 3*w₁ + m₀ + 2*a₀ + s₀ ≤ h₀)
    (hg : 3*w₁+j₀+20*T₀+w₁+m₀+H₀+8 ≤ h₀) :
    ∃ E, (∀ x, E x → D x) ∧ eps v₀ ≤ pr E ∧ Separate3 E F ∧
      ∃ S : Sheet p, S.Bounded E h₀ (r+a₁) R₀ k₀ ∧ S.Exact E F h₀ := by
  obtain ⟨n₂,hn,hn',B,E,hE,he,hF,_,l',hl,R₁,q,hq,hq',_,a,ha,V,z,hz,hsize,hv⟩ := h
  refine ⟨E,fun x hx => inside (M:=M) x (hE _ hx),he,hF,layerSheet R₁ q n₂ V z,
    layer_bounded R₁ q n₂ V z hE hq hq' hn hn' hl ha hz hsize hf,
    layer_exact R₁ q n₂ V z ?_⟩
  intro t ht
  obtain ⟨w,v,hw,_,hb,hr',hi⟩ := hv t ht
  have h' := radius_price (t:=T₀) (m:=m₀) (a:=H₀)
    (F₁.lifted.size.trans hd) (U.rank.trans hr) hq'
  exact ⟨w,v,hw,hb.trans (h'.trans (pow_le_pow_right₀ (by norm_num) hg)),hr',hi⟩

#print axioms Decoded.expose

end Packet
end Plan
end Return.Anchored

end Cyclic.Orders.Joint.Response
end
