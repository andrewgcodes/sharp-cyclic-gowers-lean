import OrdersRecloseTrio

/-! A single extension both annihilates every
integral point of the selected spaces and supplies strictly
more than the cutoff number of frequencies for every
bounded discrepancy outside those spaces. -/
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

open Denom.Exact (ev)
open NearFour.Exact.KernelGrid (cast)
variable {d p n b r N M : ℕ} [Fact (Nat.Prime p)] {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (χ : Vec d →ₗ[ℝ] V) (s : Fin 3 → ℕ)


set_option maxHeartbeats 2400000 in
theorem three_lists (g : Fin d → Cells s → ZMod p)
    (hs : ∀ i, s i ≤ r) (hb : 1 ≤ b) (hp : 2^(n+3) ≤ p)
    (hN : 2 ≤ N) (hr : r ≤ N) (hM : M ≤ 2^N) (hl : 2^(N^5) < p) :
    ∃ U : Set (Vec d →ₗ[ℝ] ℝ), (∀ k ∈ U, Tube χ (eps (n+4)) k) ∧
      (∀ i (z : Fin (s i) → ℤ), (∀ j, (z j).natAbs ≤ M) →
        cast (s i) z ∉ killed s g U M i →
        2^(n*b) < (spectrum (residueMap g) (testRow s p) U ⟨i,z⟩).card) ∧
      ∃ m ≤ 3*r*b, ∃ ω : Fin m → Vec d, (∀ i, ‖ω i‖ ≤ 1) ∧
        ∀ l, Tube (enlarged χ ω) (eps (n+4)) l →
          ∀ i (z : Fin (s i) → ℤ), cast (s i) z ∈ killed s g U M i →
            ev (slot s g i (l.comp (insertTop m))) z = 0 := by
  obtain ⟨U,hU,hS,m,hm,ω,hω,hk⟩ := extension χ (testRow s p) g hb hp
  refine ⟨U,hU,?_,m,hm.trans (Nat.mul_le_mul_right _ (cells_bound (p:=p) s hs)),ω,hω,?_⟩
  · intro i z hz he
    exact lt_of_not_ge fun h =>
      he (weak_mem U (slot s g i) z hz (fun k ha => hS ⟨i,z⟩ h k ha))
  intro l h i z hz
  exact weak_zero U (slot s g i) hN ((hs i).trans hr) hl hM _ (hk l h) z hz

#print axioms three_lists

end Cyclic.Orders.Joint.Reclose
end
