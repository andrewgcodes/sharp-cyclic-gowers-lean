import OrdersMarkTriple

/-! A line quadruple on a marked panel satisfies both the
input and real frequency identities. The support is needed
only at its four actual corners. -/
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


open Return.Anchored.Plan.Packet (point Panel locate)
variable {i j l : Fin 3} {z x : ZMod p} {q : Point (ZMod p)}
  {Y : ZMod p → ZMod p → Point (ZMod p)} (P : Panel i j l z Y)

omit [NeZero p] in
theorem on_line {F : Point (ZMod p) → ℝ} (hs : Separate3 D F)
    (i : Fin 3) (x y : ZMod p) :
    Freiman (D ∘ point i x y) (F ∘ point i x y) := by
  fin_cases i
  · exact hs.first x y
  · exact hs.second x y
  exact hs.third x y

include P
omit [NeZero p] in
theorem on_panel {F : Point (ZMod p) → ℝ} (hs : Separate3 D F)
    (h : Quad (D ∘ Y x) q) : alt4 (F ∘ Y x) q = 0 := by
  let r := TripleSlope.companion j (Y x 0)
  have he : Y x = point j r.1 r.2 := by
    funext y
    have h₀ := TripleSlope.again j (Y x y)
    rw [P.within_j,← locate,P.second] at h₀
    exact h₀.symm
  rw [he] at h ⊢
  exact Alternating.zero (on_line hs j r.1 r.2) h

omit [NeZero p] in
lemma used_here {y : ZMod p} (hy : D (Y x y)) : used D j y :=
  ⟨_,hy,(locate j _).symm.trans (P.second x y)⟩

omit [NeZero p] in
theorem visible (hs : Good X n D j) (h : Quad (D ∘ Y x) q) : alt4 X q = 0 :=
  Alternating.zero hs.1 (Alternating.weaken h fun _ hy => used_here P hy)

#print axioms on_panel
#print axioms visible
end Refine
end Cyclic.Orders.Joint.Response
end
