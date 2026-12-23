import OrdersGainWord

/-! Counting modulo the given error progression suffices.
Its logarithmic contribution to the final growth bound is charged
just once. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gain
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}

open Response (Point)
open Denom.Exact (ev IBox)
open Cyclic.Orders.Joint.Packing (Growth)
variable {p d l b : ℕ} [Fact (Nat.Prime p)]


open Capacity (offsets in_offsets offsets_card)
variable {e J : ℕ}

def Relative (s J e : ℕ) (P : Fin d → ℝ) (E : ℝ → Prop) :=
  ∃ T : Finset ℝ, T.card ≤ 2^J ∧
    ∀ x, Packing.Sum E (2^(2*s)) x → ∃ y ∈ T, IBox e P (x-y)

theorem grow {P : Fin d → ℝ} {E : ℝ → Prop} (h : Relative s J e P E)
    (hK : J+(e+2)*d ≤ s*k) : Growth s k E := by
  obtain ⟨T,hT,hc⟩ := h
  let read := fun z : ℝ × (Fin d → ℤ) => z.1 + ev P z.2
  refine ⟨(T ×ˢ offsets d e).image read,?_,?_⟩
  · apply card_image_le.trans
    rw [card_product]
    apply (Nat.mul_le_mul hT offsets_card).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hK
  intro x hx
  obtain ⟨y,hy,z,hz,he⟩ := hc x hx
  refine mem_image.mpr ⟨(y,z),mem_product.mpr ⟨hy,in_offsets _ ?_⟩,?_⟩
  · intro i
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hz i
  change y + ev P z = x
  rw [← he]
  abel

#print axioms grow
end Cyclic.Orders.Joint.Gain
end
