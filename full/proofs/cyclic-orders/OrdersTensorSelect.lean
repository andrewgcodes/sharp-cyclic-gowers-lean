import OrdersTensorPass

/-! Instantiate the common extension on the
actual real readout and the actual three mixed frequency
lists. Every integral row in a selected space is invisible
to every probe of the enlarged list. -/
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


variable (S γ U) in
abbrev Sheet.kernelAt (t : ℕ) :=
  killed S.newWidth (S.generators γ) U (2^t)

variable (S γ U ω) in
structure Sheet.Selected (t B b : ℕ) : Prop where
  tube : ∀ k ∈ U, Tube S.fullMap (eps (B+4)) k
  wide : Wide S.newWidth (S.generators γ) U t (B*b)
  small : ∀ i, ‖ω i‖ ≤ 1
  kill : ∀ l, Tube (enlarged S.fullMap ω) (eps (B+4)) l →
    Sheet.Annihilates (S.kernelAt γ U t) γ (l.comp (insertTop m))

set_option maxHeartbeats 1600000 in
theorem Sheet.Bounded.select (h : S.Bounded D n r q a)
    (γ : Fin S.d → ZMod p) (hN : 2 ≤ N) (hr : r ≤ N) (ht : t ≤ N)
    (hb : 1 ≤ b) (hp : 2^(B+3) ≤ p) (hl : 2^(N^5) < p) :
    ∃ (U : Set (Vec (S.q+S.width) →ₗ[ℝ] ℝ)) (m : ℕ), m ≤ 3*r*b ∧
      ∃ ω : Fin m → Vec (S.q+S.width), S.Selected γ U ω t B b := by
  obtain ⟨U,hU,hw,m,hm,ω,hω,hk⟩ := Reclose.wide_extension S.fullMap S.newWidth
    (S.generators γ) h.newRank hb hp hN hr ht hl
  refine ⟨U,m,hm,ω,hU,hw,hω,?_⟩
  intro l hL i z hz
  have hi := (Reclose.smaller_tube S.fullMap ω (eps_pos _).le hL).1
  rw [Sheet.frequency_slot γ hi]
  exact hk l hL i z hz

#print axioms Sheet.Bounded.select

end Cyclic.Orders.Joint.Response
end
