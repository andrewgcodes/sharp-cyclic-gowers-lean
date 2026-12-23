import OrdersBothStep

/-! Both directions of the projected defect estimate are
preserved under restriction and a common multiplication. -/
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

variable {c b : ℕ} {S : Point (ZMod p) → Prop}

omit [NeZero p] in
theorem Chosen.move (h : Chosen π m D i g)
    (hs : ∀ z, S z → D z) (hc : c ≤ 2^n) (hb : n+m ≤ b) :
    Chosen π b S i (fun x y => c • g x y) := by
  constructor
  · intro z q hq
    exact (h.1.mono hs hc z q hq).mono (pow_le_pow_right₀ (by norm_num) hb)
  intro z q hq
  apply Close.mono _ (pow_le_pow_right₀ (by norm_num) hb)
  apply scale _ hc
  exact h.2 z q (Alternating.weaken hq (by rintro x ⟨y,hy⟩;exact ⟨y,hs _ hy⟩))

omit [NeZero p] in
theorem Inside.move {f : Point (ZMod p) → G} (h : Inside π m D f)
    (hs : ∀ z, S z → D z) (hc : c ≤ 2^n) (hb : n+m ≤ b) :
    Inside π b S (fun z => c • f z) :=
  fun j x y q hq => (h.mono hs hc j x y q hq).mono (pow_le_pow_right₀ (by norm_num) hb)

#print axioms Chosen.move
#print axioms Inside.move
end Refine
end Cyclic.Orders.Joint.Response
end
