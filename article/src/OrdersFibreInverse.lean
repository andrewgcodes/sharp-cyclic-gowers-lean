import OrdersFibrePrime
import OrdersFibreTest
import OrdersFibreAgreement
import OrdersControlTransferChar
import OrdersPartnersTransferAll

/-! Concrete prime reduction. All dependences on the model, including
the length scale of its metric, are in the explicit geometric inputs. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Gowers Gowers.Glue Nil.Transfer
open scoped ComplexConjugate
set_option autoImplicit false

variable {s k p r : ℕ}

lemma chart_circle (hs : 2 ≤ s) : (circle s hs).ChartBound 8 := by
  refine ⟨by norm_num,?_,?_⟩
  · intro R hR x y x' y' _ _ _ _
    have h₁ : (2:ℝ) ≤ 8*R^(circle s hs).step := by
      linarith [one_le_pow₀ (n := (circle s hs).step) hR]
    change ‖(x+y) - (x'+y')‖ ≤ _
    rw [add_sub_add_comm]
    apply (norm_add_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (by positivity))
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  · intro R hR x y _ _
    have h₁ : (1:ℝ) ≤ 8*R^(circle s hs).step := by
      linarith [one_le_pow₀ (n := (circle s hs).step) hR]
    have hi (x : Nil.Vec 1) : (circle s hs).inv x = -x :=
      (circle s hs).inv_unique (add_neg_cancel x)
    rw [hi,hi,neg_sub_neg,norm_sub_rev]
    exact le_mul_of_one_le_left (norm_nonneg _) h₁

theorem character [NeZero p] (hk : 1 ≤ k) (ξ : ZMod p) : Test k 3 (chi ξ) := by
  have hs : 2 ≤ k+1 := by omega
  let G := circle (k+1) hs
  let u := Control.Period.frequency ξ
  have hu : G.Linear p u := by
    rw [Nil.Model.Linear,freq_pow]
    exact Control.Period.frequency_linear ξ
  have hM : (2:ℝ)^3 = 8 := by norm_num
  refine ⟨1,by decide,G,rfl,by rw [hM]; exact chart_circle hs,_,hu.polynomial,
    Control.Period.angle,by rw [hM]; exact angle_bound hs,?_⟩
  intro x
  rw [Nil.Model.orbit,freq_pow]
  exact Control.Period.angle_chi _ _

theorem product_at (r : ℕ) (hp : Products r) : ProductAt r (@Test (r+1)) := by
  refine ⟨fun h => h.mono,fun h => h.conj,⟨3,?_⟩,hp⟩
  intro p _ ξ
  exact (character (Nat.succ_pos r) ξ).conj

theorem geometry_at (r : ℕ) (hD : Descriptors r) (hc : Cells r) (ha : RealizesAt r) :
    GeometryAt r (@Distance (r+1)) (@Test (r+1)) :=
  ⟨fun h => h.mono,hD,hc,ha⟩

theorem inverse (r : ℕ) (hr : 1 ≤ r) (hD : Descriptors r) (hc : Cells r)
    (ha : RealizesAt r) (hp : Products r) : Prime (r+2) (@Test (r+1)) :=
  prime hr (geometry_at r hD hc ha) (product_at r hp)

theorem Prime.bound (h : Prime s (@Test k)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ δ : ℝ, Sharp.eps n ≤ δ/2048 →
      Nil.PrimeBound s (fun p => Test (H := ZMod p) k (n^C)) P (δ/2048) (Sharp.eps (C*n)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := h n hn
  refine ⟨P,?_⟩
  intro δ hd p _ hp hlarge f hf hu
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  rw [Nat.mul_comm C n]
  exact hP hlarge hf (hd.trans hu)

#check @inverse
#print axioms character
#print axioms inverse
#print axioms Prime.bound
end Cyclic.Orders.Fibre
end
