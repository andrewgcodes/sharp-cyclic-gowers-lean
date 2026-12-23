import OrdersFractionLine

/-! Trim by actual completion degree before
applying any pair restriction. A dense arbitrary restriction
of the trimmed pairs then returns to a dense triple set. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Exact.Pivot (axis expansion)
open NearFour.Slope (Y read Quad alt4)
open TripleSlope (companion entry)
open Coord (integral)
open Denom.Exact (ev)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n r q a : ℕ} {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    (S : Sheet p)
open Refine (shadow)
open TripleSlope (turn)
open Return.Anchored.Plan.Packet (point)
variable {S} [NeZero p] {i : Fin 3} {v m : ℕ} {E : Point (ZMod p) → Prop}
    {T : ZMod p × ZMod p → Prop}


def pairCompletion (D : Point (ZMod p) → Prop) (i : Fin 3) (z : ZMod p × ZMod p)
    (t : ZMod p) := D (point i z.1 z.2 t)

def supportedPairs (D : Point (ZMod p) → Prop) (i : Fin 3) (v : ℕ)
    (z : ZMod p × ZMod p) := eps v ≤ pr (pairCompletion D i z)

def onPairs (D : Point (ZMod p) → Prop) (i : Fin 3) (T : ZMod p × ZMod p → Prop)
    (x : Point (ZMod p)) := D x ∧ T (companion i x)

lemma completion_mass (i : Fin 3) (h : eps n ≤ pr D) :
    eps (n+1) ≤ pr (supportedPairs D i (n+1)) := by
  let e := (Equiv.prodComm (ZMod p × ZMod p) (ZMod p)).trans (turn i)
  exact Joint.Scale.popular (pairCompletion D i) (h.trans_eq (Ordered.pr_bij e D).symm)

lemma supportedPairs.inside {x y : ZMod p} (h : supportedPairs D i v (x,y)) :
    shadow D i x y := Cube.pr_exists ((eps_pos v).trans_le h)

lemma onPairs.mass (h : ∀ z, T z → supportedPairs D i v z) (ht : eps m ≤ pr T) :
    eps (m+v) ≤ pr (onPairs D i T) := by
  let e := (Equiv.prodComm (ZMod p × ZMod p) (ZMod p)).trans (turn i)
  have h₀ := Cube.pr_partial T (fun z t => pairCompletion D i z t ∧ T z) (b:=eps v)
    (fun z hz => (show eps v ≤ pr (pairCompletion D i z) from h z hz).trans (Cube.pr_mono fun _ he => ⟨he,hz⟩))
  rw [← Ordered.pr_bij e (onPairs D i T)]
  have h₁ := (mul_le_mul_of_nonneg_right ht (eps_pos v).le).trans h₀
  rw [Ordered.eps_add']
  refine h₁.trans (Cube.pr_mono ?_)
  rintro ⟨z,t⟩ ⟨ha,hb⟩
  exact ⟨ha,by change T (companion i (point i z.1 z.2 t));rwa [(TripleSlope.on_line i z t).1]⟩

omit [NeZero p] in
lemma onPairs.support (x y : ZMod p) (h : shadow (onPairs D i T) i x y) : T (x,y) := by
  obtain ⟨z,hz⟩ := h
  have he := hz.2
  rwa [(TripleSlope.on_line i (x,y) z).1] at he

#print axioms completion_mass
#print axioms supportedPairs.inside
#print axioms onPairs.mass
#print axioms onPairs.support

end Cyclic.Orders.Joint.Response
end
