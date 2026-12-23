import OrdersRecloseFour

/-! One real functional serves every line square
for the same integral probe. The coarse table is retained
as a phase in full, even if its variation is large. -/
noncomputable section
namespace Cyclic.Orders.Joint.Reclose
open Finset Module
open NearFour (Vec)
open Coord (integral)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

open Pivot (axis expansion)
variable {d q m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Vec m →ₗ[ℝ] Vec q) (A : Vec m →ₗ[ℝ] V) (χ : Vec q →ₗ[ℝ] V)
open NearFour.Slope (alt4 Quad)
open Response (Point)
variable {p : ℕ} {T : ZMod p → Prop} {u : Point (ZMod p)}
    {R ρ : ℝ} {F : ZMod p → Vec d} {k : Vec d →ₗ[ℝ] ℝ}


theorem angular {Λ : Vec (q+m) →ₗ[ℝ] V}
    {l : Vec (q+m) →ₗ[ℝ] ℝ} (hl : Tube Λ ρ l) (hρ : 0 ≤ ρ) :
    ∃ α : V →ₗ[ℝ] ℝ, ∀ {T : ZMod p → Prop} {u : Point (ZMod p)}
      {G : ZMod p → Vec (q+m)} {Q : ZMod p → Vec q}
      {w : ZMod p → Vec m} {C Y : ZMod p → V} {R : ℝ},
      Quad T u → alt4 Q u = 0 → alt4 Y u = 0 →
      (∀ x, T x → ‖G x‖ ≤ R) →
      (∀ x, T x → Λ (G x) + C x = Y x) →
      (∀ x, T x → integral (G x - model B (Q x) (w x))) →
      ∃ n : ℤ, |(l.comp (shear B)) (alt4 w u) + α (alt4 C u) - n| ≤ ρ*(4*R) := by
  obtain ⟨hi,α,hα⟩ := hl
  refine ⟨α,?_⟩
  intro T u G Q w C Y R hu hQ hY hb hv hm
  obtain ⟨n,hn⟩ := hi _ (alt_shear B hu hQ hm)
  rw [map_sub] at hn
  have hh := (hα (alt4 G u)).trans
    (mul_le_mul_of_nonneg_left (alt_bound hu hb) hρ)
  rw [alt_read Λ hu hY hv,map_neg,sub_neg_eq_add] at hh
  refine ⟨-n,?_⟩
  rw [LinearMap.comp_apply,Int.cast_neg,← hn,show
    l (shear B (alt4 w u)) + α (alt4 C u) - -(l (alt4 G u) - l (shear B (alt4 w u))) =
      l (alt4 G u) + α (alt4 C u) by ring]
  exact hh

#print axioms angular

end Cyclic.Orders.Joint.Reclose
end
