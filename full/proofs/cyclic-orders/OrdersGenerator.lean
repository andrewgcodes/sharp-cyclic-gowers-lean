import OrdersGeneratorLift

/-! Boundedly many actual sums generate every requested value after
one integer multiplier. No cancellation of this multiplier is used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Short
open Finset Function
open NearFour.Exact
open NearFour.Exact.DenomGrid (select_values toggle bits_lcm)
open NearFour.Anchor (Free read read_apply input relation)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] {S : Set G} {K m R : ℕ}

theorem generators (hK : 4 ≤ K) (h₀ : 0 ∈ S) (hr : R+1 ≤ K^3)
    (T : Finset G) (ht : sums (K^5) S ⊆ T) (hc : T.card ≤ K^R) :
    ∃ m ≤ R, ∃ (u : Fin m → G) (D : ℕ), 1 ≤ D ∧ D ≤ K^2 ∧
      (∀ i, u i ∈ sums K S) ∧ ∀ x ∈ S, ∃ z : Fin m → ℤ,
        (∀ i, (z i).natAbs ≤ K^8) ∧ D • x = read u z := by
  obtain ⟨m,hm,u,hu⟩ := frame (by omega : 2 ≤ K) h₀ hr T ht hc
  choose! w hw using fun x hx => legal_of_frame hu (x:=x) hx
  let f := cls u (3*K^4) w
  have ho (x) (hx : x ∈ sums K S) : ∃ d : ℕ, 1 ≤ d ∧ d ≤ K ∧ d • f x = 0 := by
    obtain ⟨d,hd,hk,z,hx',hz⟩ := (hw x hx).2
    exact ⟨d,hd,hk,kill hx' hz⟩
  obtain ⟨D,hD,hd,h⟩ := uniform_order h₀ (by omega : 1 ≤ K) f ho
    (fun x hx y hy hz => additive (hw x hx) (hw y hy) (hw _ hz))
  refine ⟨m,hm,u,D,hD,hd,hu.mem,?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := recover (h x hx) (hw x (sums_single h₀ (by omega : 1 ≤ K) hx)).1
  refine ⟨z,fun i => (hz i).trans ?_,he⟩
  have h₁ : m ≤ K^3 := by omega
  have h₂ : D*K ≤ K^3 := by rw [pow_succ];exact Nat.mul_le_mul_right _ hd
  calc
    _ ≤ K^3 + K^3*(3*K^4) := Nat.add_le_add h₂ (Nat.mul_le_mul_right _ h₁)
    _ ≤ K^7 + K^3*(3*K^4) := Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by decide)) _
    _ = 4*K^7 := by ring
    _ ≤ _ := by rw [show K^8 = K*K^7 by ring]; exact Nat.mul_le_mul_right _ hK

#print axioms generators
end Cyclic.Orders.Joint.Short
end
