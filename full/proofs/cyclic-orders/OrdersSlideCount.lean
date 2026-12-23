import OrdersSlideSeparate

/-! The padding cardinality cancels completely when the
distinct sums are counted against the relative growth budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

variable {p r u : ℕ} [Fact (Nat.Prime p)]

theorem count (h : Test.Sparse A z q J)
    (v : Fin r → I → ℝ) (hv : ∀ j, v j ∈ Small A s) (hi : LinearIndependent ℝ v)
    (hp : (r+1)*p+(r+1)*p ≤ 2^n) (hs : n+2 ≤ s) (hn : n ≤ q) :
    p^r ≤ 2^J := by
  obtain ⟨u,hu,c,hc,he⟩ := encode v hi
  obtain ⟨b,hb⟩ := independent (p:=p) c hc hu
  have hf := separate v hv c he h.1 b hb hp hs
  let Y := word (p:=p) z b
  have ht : ∀ w ∈ univ.image Y, cost w ≤ 2^q := by
    intro w hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact (digit_cost _ _ _).trans ((show (r+1)*p ≤ 2^n by omega).trans
      (Nat.pow_le_pow_right (by decide) hn))
  have hu' := h.2 _ ht
  rw [image_image,card_image_of_injective _ hf,card_univ,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,mul_comm (Fintype.card W)] at hu'
  exact Nat.le_of_mul_le_mul_right hu' (Fintype.card_pos (α:=W))

#print axioms count
end Cyclic.Orders.Joint.Slide
end
