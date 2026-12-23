import OrdersTensorTurns

/-! The angular tests have simultaneous offsets
on the whole probe set, even though different probes can
use different real functionals. -/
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


lemma move_turns {x y c R : ℝ} (h : turns x = turns y)
    (ht : ∃ a : ℤ, |x+c-a| ≤ R) : ∃ b : ℤ, |y+c-b| ≤ R := by
  have he : turns (x-y) = 0 := by rw [map_sub,h,sub_self]
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff 1).mp he
  rw [zsmul_eq_mul,mul_one] at hz
  obtain ⟨a,ha⟩ := ht
  refine ⟨a-z,?_⟩
  rwa [Int.cast_sub,hz,show y+c-((a:ℝ)-(x-y))=x+c-a by ring]

variable (S U α) in
def Sheet.Screens (D : Point (ZMod p) → Prop) :=
  ∀ l ∈ U, ∀ (i : Fin 3) (x y : ZMod p) (u : Point (ZMod p)),
    Quad (D ∘ point i x y) u → ∃ z : ℤ,
    |(l.comp (shear S.mixedTop)) (S.square i x y u) +
      α l (alt4 (S.table ∘ point i x y) u) - z| ≤ 1/64

omit [Fact (Nat.Prime p)] in
lemma Sheet.radius_works (S : Sheet p) (hw : S.width ≤ 2^m) (hb : 2*n+m+6 ≤ B) :
    eps (B+4) * (4*S.radius n) ≤ 1/64 := by
  refine le_trans ?_ (S.radius_small (n:=n) hw)
  apply mul_le_mul_of_nonneg_right (eps_le (by omega))
  unfold Sheet.radius
  positivity

set_option maxHeartbeats 1700000 in
theorem Sheet.Prepared.screen (h : S.Prepared D F n r q a) (hf : Separate3 D F)
    (ht : ∀ l ∈ U, Tube S.fullMap (eps (B+4)) l)
    (hr : eps (B+4) * (4*S.radius n) ≤ 1/64) :
    ∃ α, S.Screens U α D := by
  choose! f hf' using fun l hl => h.angles hf (ht l hl)
  refine ⟨fun l x => f l x,?_⟩
  intro l hl i x y u hu
  obtain ⟨z,hz⟩ := hf' l hl i x y u hu
  exact ⟨z,hz.trans hr⟩

#print axioms move_turns
#print axioms Sheet.radius_works
#print axioms Sheet.Prepared.screen

end Cyclic.Orders.Joint.Response
end
