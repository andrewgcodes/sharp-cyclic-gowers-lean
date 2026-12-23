import OrdersPadLength

/-! Push the relative growth inequality to a coordinate
lattice. Neither the embedding dimension nor the size of
the original alphabet is charged. -/
noncomputable section
namespace Cyclic.Orders.Joint.Padded
open Finset
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E]
  {S : Finset (I → ℤ)} {m q J k n s b : ℕ} {A : I → E} {F : I → ℝ}

variable (L : E →+ Z m) (hL : Function.Injective L)
include hL

theorem Grid.sparse (h : Grid A S b q J) (hn : n+b ≤ q) :
    Test.Sparse (fun i => L (enlarge S A i)) (pad S) n J := by
  refine ⟨fun i j he => Subtype.ext (h.injective i.property j.property (hL he)),?_⟩
  intro U hu
  have hw : ∀ u ∈ U.image (eval (represent S)), cost u ≤ 2^q := by
    intro x hx
    obtain ⟨w,h₁,rfl⟩ := mem_image.mp hx
    exact (expand_cost h.length (hu w h₁)).trans (Nat.pow_le_pow_right (by decide) hn)
  have hh := h.growth _ hw
  have he : U.image (eval (fun i => L (enlarge S A i))) =
      ((U.image (eval (represent S))).image (eval A)).image L := by
    rw [image_image,image_image]
    exact image_congr fun w _ => by rw [Menu.eval_map,expand];rfl
  rw [he,Fintype.card_coe,mul_comm]
  exact card_image_le.trans hh

theorem Grid.covered (h : Grid A S b q J) (hn : n+b ≤ q) {a : ℕ}
    (hc : ∃ T : Finset ℝ, T.card ≤ 2^a ∧ ∀ w : I → ℤ, cost w ≤ 2^q →
      eval A w = 0 → eval F w ∈ T) :
    Gate.Covered (fun i => L (enlarge S A i)) (enlarge S F) n a := by
  obtain ⟨T,ht,he⟩ := hc
  refine ⟨T,ht,fun w hw => ?_⟩
  rw [expand]
  apply he _ ((expand_cost h.length hw.1).trans (Nat.pow_le_pow_right (by decide) hn))
  have hh := hw.2
  rw [Menu.eval_map,expand] at hh
  exact hL (hh.trans (map_zero L).symm)

#print axioms Grid.sparse
#print axioms Grid.covered
end Cyclic.Orders.Joint.Padded
end
