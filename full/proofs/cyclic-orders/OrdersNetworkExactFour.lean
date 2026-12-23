import OrdersNetworkExactFourFinite
import OrdersNetworkExactFourChoose

/-! Positive retention for adaptive halving with balanced signed sums.
Only the number of stages and the logarithm of label doubling enter
the loss, independently of the size of the test set or its widths. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}

theorem retention : Retention := by
  intro A hA
  obtain ⟨C,hC⟩ := exists_nat_gt (4 * (Retain.constant * A))
  refine ⟨C+1,Nat.succ_pos _,?_⟩
  intro G _ n N hn hN S hS hd state h₀ hs
  have : Nonempty ↥S := hS.to_subtype
  obtain ⟨K,hK,hF,X,hi,hφ,hx⟩ := Retain.model S N
  let φ : ↥S × ↥S → ↥(S-S) := fun z => ⟨z.1.val-z.2.val,sub_mem_sub z.1.property z.2.property⟩
  have : Nonempty ↥(S-S) := ⟨φ (Classical.arbitrary _)⟩
  have hh : determines φ (diff X X) :=
    fun u v h => hφ u v (congrArg Subtype.val h)
  have hc : Fintype.card ↥(S-S) ≤ 2^(A*n)*Fintype.card ↥S := by
    simpa only [Fintype.card_coe] using hd
  obtain ⟨μ,hμ⟩ := Retain.initial X hi φ hh hc
  have hl : (0:ℝ) < ↑(A*n) := by exact_mod_cast Nat.mul_pos hA hn
  obtain ⟨ν,hν,hb⟩ := Retain.iterate (fun i : ↥S => i.val) hμ hl
    (Nat.cast_le.mpr hN) hx state h₀ hs
  refine ⟨ν,hν,?_⟩
  have he : 2 * Retain.deficit ν ≤ (↑((C+1)*n):ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg (α:=ℝ) n)
    push_cast at hb ⊢
    linarith only [h₁,hb,Nat.cast_nonneg (α:=ℝ) n]
  simpa only [Fintype.card_coe] using Retain.many ν he

#print axioms retention

end Cyclic.Orders.NearFour.Exact
end
