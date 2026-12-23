import OrdersRecloseGuard

/-! Append just the columns required for the
conditional small images. Every integral test of the enlarged
readout in the tube restricts to a probe in the final set. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
open Sharp (eps)
variable {d m p n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (ω : Fin m → Vec d)
    {l : Vec (d+m) →ₗ[ℝ] ℝ} {ρ : ℝ}
variable {I Y : Type} [Fact (Nat.Prime p)] [AddCommGroup Y] [Module (ZMod p) Y]
    [FiniteDimensional (ZMod p) Y] {b : ℕ}
    (f : (Vec d →ₗ[ℝ] ℝ) → Y) (L : I → Y →ₗ[ZMod p] ZMod p)


def Realizable (f : (Vec d →ₗ[ℝ] ℝ) → Y) (L : I → Y →ₗ[ZMod p] ZMod p) :=
  ∀ h : I × ZMod p, ∃ w : Vec d, ‖w‖ ≤ 1 ∧
    ∀ k : Vec d →ₗ[ℝ] ℝ, (∀ x, integral x → ∃ z : ℤ, k x = z) →
      ZMod.toAddCircle (h.2 * L h.1 (f k)) = (k w : UnitAddCircle)

set_option maxHeartbeats 1600000 in
theorem cover_columns (hb : 1 ≤ b) (hp : 2^(n+3) ≤ p) (hw : Realizable f L) :
    ∃ U : Set (Vec d →ₗ[ℝ] ℝ), (∀ l ∈ U, Tube χ (eps (n+4)) l) ∧
      settled f L (2^(n*b)) U ∧
      ∃ m ≤ finrank (ZMod p) Y * b, ∃ ω : Fin m → Vec d, (∀ i, ‖ω i‖ ≤ 1) ∧
        ∀ l, Tube (enlarged χ ω) (eps (n+4)) l → l.comp (insertTop m) ∈ U := by
  let D := {l | Tube χ (eps (n+4)) l}
  obtain ⟨U,S,hU,hs,ha,hc⟩ := joint_detection f L hb hp D
  choose w hn he using hw
  let ω := fun i : Fin S.card => w (S.equivFin.symm i).val
  have hω : ∀ i, ‖ω i‖ ≤ 1 := fun i => hn _
  refine ⟨U,fun _ h => hU h,hc,S.card,hs,ω,hω,?_⟩
  intro l hl
  have hj := smaller_tube χ ω (eps_pos _).le hl
  apply ha _ hj
  intro t ht
  let i := S.equivFin ⟨t,ht⟩
  have hi : ω i = w t := by simp [ω,i]
  apply column_detect χ ω (i:=i) hω hl
  rw [hi]
  exact he t _ hj.1

#print axioms cover_columns

end Cyclic.Orders.Joint.Reclose
end
