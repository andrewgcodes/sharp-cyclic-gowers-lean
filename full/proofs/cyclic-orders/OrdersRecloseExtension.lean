import OrdersRecloseRealize

/-! A single bounded extension works for every
weak indexed character. The ambient dimension counts only
the space of output frequencies. -/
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


theorem extension (g : Fin d → Y) (hb : 1 ≤ b) (hp : 2^(n+3) ≤ p) :
    ∃ U : Set (Vec d →ₗ[ℝ] ℝ), (∀ l ∈ U, Tube χ (eps (n+4)) l) ∧
      settled (residueMap g) L (2^(n*b)) U ∧
      ∃ m ≤ finrank (ZMod p) Y * b, ∃ ω : Fin m → Vec d, (∀ i, ‖ω i‖ ≤ 1) ∧
        ∀ l, Tube (enlarged χ ω) (eps (n+4)) l → l.comp (insertTop m) ∈ U :=
  cover_columns χ (residueMap g) L hb hp (realized L g)

#print axioms extension

end Cyclic.Orders.Joint.Reclose
end
