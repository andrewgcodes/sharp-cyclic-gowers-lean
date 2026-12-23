import OrdersTensorBoth

/-! Remove the common exceptional set and retain
simultaneous control of every transverse discrepancy on
every surviving square. -/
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
open Reclose (Tube Retraction Wide killed enlarged insertTop)
variable {S} [Fact (Nat.Prime p)] {N b m B t : ℕ}
    {γ : Fin S.d → ZMod p} {U : Set (Vec (S.q+S.width) →ₗ[ℝ] ℝ)}
    {ω : Fin m → Vec (S.q+S.width)}
open Refine (used shadow left right)
open Return.Anchored.Plan.Packet (point)
open Reclose (turns shear slot)
open NearFour.Exact (center)
open NearFour.Exact.KernelGrid (cast)
open Capacity (offsets)
variable {i j : Fin 3} {x y : ZMod p} {u : Point (ZMod p)}
    {E : Point (ZMod p) → Prop}
    {α : (Vec (S.q+S.width) →ₗ[ℝ] ℝ) → ℝ → ℝ}


lemma alternate (i j : Fin 3) (h : i ≠ j) : j = left i ∨ j = right i := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

variable (S γ U) in
def Sheet.Controlled (t : ℕ) (E : Point (ZMod p) → Prop) :=
  ∀ (i j : Fin 3), i ≠ j → ∀ x y u,
    Quad (E ∘ point i x y) u → (S.slope j).lower.line i j x y u ∈ S.kernelAt γ U t j

lemma present_square (hg : ∀ t, E t → ∀ i, ¬S.Obstruction γ U α (n+2) i (companion i t))
    (hu : Quad (E ∘ point i x y) u) : ¬S.Obstruction γ U α (n+2) i (x,y) := by
  have h := hg (point i x y u.1) hu.1 i
  rwa [(TripleSlope.on_line i (x,y) u.1).1] at h

set_option maxHeartbeats 2700000 in
theorem Sheet.Prepared.controlled (h : S.Prepared D F n r q a) (hf : Separate3 D F)
    (hγ : S.Characters γ) (ht : S.Selected γ U ω (n+2) B b)
    (hD : eps n ≤ pr D) (hr : eps (B+4) * (4*S.radius n) ≤ 1/64)
    (hc : Reclose.labelCost r r (n+2) (n^2) + n + 6 ≤ B*b) :
    ∃ E, (∀ x, E x → D x) ∧ eps (n+1) ≤ pr E ∧ S.Controlled γ U (n+2) E := by
  obtain ⟨α,hα⟩ := h.screen hf ht.tube hr
  obtain ⟨E,hE,he,hg⟩ := Reclose.remove_blocked S.newWidth (S.generators γ) U α
    hD h.bounded.newRank h.bounded.table_card ht.wide hc
  refine ⟨E,hE,he,?_⟩
  intro i j hne x y u hu
  have h₀ : Quad (D ∘ point i x y) u := Alternating.weaken hu (fun _ hz => hE _ hz)
  have hb := h.both hγ ht.tube hα h₀ (present_square (S:=S) (γ:=γ) (U:=U) (α:=α) hg hu)
  rcases alternate i j hne with rfl|rfl
  · exact hb.1
  exact hb.2

#print axioms alternate
#print axioms present_square
#print axioms Sheet.Prepared.controlled

end Cyclic.Orders.Joint.Response
end
