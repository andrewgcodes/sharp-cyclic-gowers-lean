import OrdersBothOrders

/-! Record a bound on the entire projected line. It
persists when later comparisons discard triples and multiply
all expressions by another integer. -/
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

def Defect (π : E →+ G) (m : ℕ) (D : Point (ZMod p) → Prop) (i : Fin 3)
    (g : ZMod p → ZMod p → G) :=
  ∀ z q, Quad (fun y => shadow D i y z) q → Close π (2^m) (alt4 (fun y => g y z) q)

def Mirror (π : E →+ G) (m : ℕ) (D : Point (ZMod p) → Prop) (i : Fin 3)
    (g : ZMod p → ZMod p → G) :=
  ∀ z q, Quad (shadow D i z) q → Close π (2^m) (alt4 (g z) q)

omit [NeZero p] in
lemma scale {q : Point (ZMod p)} {f : ZMod p → G}
    (h : Close π (2^m) (alt4 f q)) {c : ℕ} (hc : c ≤ 2^n) :
    Close π (2^(n+m)) (alt4 (fun y => c • f y) q) := by
  have he := h.nsmul c
  rw [alt4,smul_sub,smul_sub,smul_add] at he
  rw [pow_add]
  exact he.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

omit [NeZero p] in
theorem Defect.mono {S : Point (ZMod p) → Prop} (h : Defect π m D i g)
    (hs : ∀ z, S z → D z) {c : ℕ} (hc : c ≤ 2^n) :
    Defect π (n+m) S i (fun a b => c • g a b) := by
  intro z q hq
  apply scale _ hc
  exact h z q (Alternating.weaken hq (by rintro y ⟨x,hx⟩;exact ⟨x,hs _ hx⟩))

#print axioms Defect.mono
end Refine
end Cyclic.Orders.Joint.Response
end
