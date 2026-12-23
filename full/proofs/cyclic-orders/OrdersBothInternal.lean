import OrdersBothJoin

/-! Control a previously subtracted term on every
internal line of a later domain. A panel fixes all the
companion entries on the varied line. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts Freiman Realizes StableGrid)
open NearFour.Slope (alt4 Quad)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Refine
open TripleSlope (turn entry)
variable {p d n v : ℕ} [NeZero p] {X : ZMod p → Vec d} {D : Point (ZMod p) → Prop}


open Return.Anchored.Plan.Packet (point Panel)
open TripleSlope (companion entry)
open NearFour.Metric (Close)
open Joint.Scale (projected bundle)
open NearFour.ShortGrid (Coeff)
variable {i j l : Fin 3} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {g : ZMod p → ZMod p → G} {m : ℕ}

def Inside (π : E →+ G) (m : ℕ)
    (D : Point (ZMod p) → Prop) (f : Point (ZMod p) → G) :=
  ∀ j a b q, Quad (D ∘ point j a b) q → Close π (2^m) (alt4 (f ∘ point j a b) q)

omit [NeZero p] in
theorem Inside.mono {f : Point (ZMod p) → G} (h : Inside π m D f)
    {S : Point (ZMod p) → Prop} (hs : ∀ z, S z → D z) {c : ℕ} (hc : c ≤ 2^n) :
    Inside π (n+m) S (fun z => c • f z) := by
  intro j a b q hq
  exact scale (h j a b q (Alternating.weaken hq (fun _ hx => hs _ hx))) hc

omit [NeZero p] in
theorem Inside.along {f : Point (ZMod p) → G} (h : Inside π m D f)
    {z : ZMod p} {X₀ : ZMod p → ZMod p → Point (ZMod p)}
    (A₀ : Panel i j l z X₀) (t : ZMod p) (q : Point (ZMod p))
    (hq : Quad (D ∘ X₀ t) q) : Close π (2^m) (Contrast.along f X₀ q t) := by
  let y := companion j (X₀ t 0)
  have he : X₀ t = point j y.1 y.2 := by
    funext u
    have hh := TripleSlope.again j (X₀ t u)
    rw [A₀.within_j,← Return.Anchored.Plan.Packet.locate,A₀.second] at hh
    exact hh.symm
  unfold Contrast.along
  rw [he] at hq ⊢
  exact h j _ _ _ hq

#print axioms Inside.along
end Refine
end Cyclic.Orders.Joint.Response
end
