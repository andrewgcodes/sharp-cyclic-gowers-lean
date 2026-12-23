import OrdersRecloseTrim

/-! Use the same short-integer box for the
exception count and for the definition of each weak space.
No height bound is imposed on a general annihilated vector. -/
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
open Response (Point)
open Response.Refine (left right)
open Response.TripleSlope (companion)
open Capacity (offsets)
open Cube (pr)
variable {j v t : ℕ} {Z : Finset V} {D : Point (ZMod p) → Prop}
  (g : Fin d → Cells s → ZMod p) (U : Set (Vec d →ₗ[ℝ] ℝ))


def Wide (t m : ℕ) :=
  ∀ i, ∀ z ∈ offsets (s i) t, cast (s i) z ∉ killed s g U (2^t) i →
    2^m ≤ (residues U (slot s g i) z).card

lemma offset_height {z : Fin r → ℤ} (hz : z ∈ offsets r t) (i : Fin r) :
    (z i).natAbs ≤ 2^t := by
  have h : |z i| ≤ 2^t := abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hz i))
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

theorem wide_extension (hs : ∀ i, s i ≤ r) (hb : 1 ≤ b) (hp : 2^(n+3) ≤ p)
    (hN : 2 ≤ N) (hr : r ≤ N) (ht : t ≤ N) (hl : 2^(N^5) < p) :
    ∃ U : Set (Vec d →ₗ[ℝ] ℝ), (∀ k ∈ U, Tube χ (eps (n+4)) k) ∧
      Wide s g U t (n*b) ∧
      ∃ m ≤ 3*r*b, ∃ ω : Fin m → Vec d, (∀ i, ‖ω i‖ ≤ 1) ∧
        ∀ l, Tube (enlarged χ ω) (eps (n+4)) l →
          ∀ i (z : Fin (s i) → ℤ), cast (s i) z ∈ killed s g U (2^t) i →
            ev (slot s g i (l.comp (insertTop m))) z = 0 := by
  obtain ⟨U,hU,h,hrest⟩ := three_lists χ s g hs hb hp hN hr
    (Nat.pow_le_pow_right (by decide) ht) hl
  refine ⟨U,hU,?_,hrest⟩
  intro i z hz he
  exact (h i z (offset_height hz) he).le

#print axioms offset_height
#print axioms wide_extension

end Cyclic.Orders.Joint.Reclose
end
