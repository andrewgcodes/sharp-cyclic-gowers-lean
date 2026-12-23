import OrdersDefs
import GowersChoice

/-! Uniform random digit correction of a modular alternating sum.
Each signed term can supply any of the three unit offsets. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]

lemma offset_target (n : ℕ) (j : ℤ) (h : |j| ≤ 1) :
    ∃ u : ZMod 3, (-1 : ℤ)^n * offset u = j := by
  let a := (-1 : ℤ)^n * j
  have ha : |a| ≤ 1 := by simpa [a,abs_mul] using h
  have hu : ∃ u : ZMod 3, offset u = a := by
    have := abs_le.mp ha
    refine ⟨(⟨(a+1).toNat,by omega⟩ : Fin 3),?_⟩
    change ((a+1).toNat : ℤ) - 1 = a
    omega
  obtain ⟨u,hu⟩ := hu
  exact ⟨u,by rw [hu,show a = _ from rfl,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]⟩

lemma offset_sum (s : Finset (Word k)) (j : ℤ) (h : |j| ≤ s.card) :
    ∃ u : Word k → ZMod 3, ∑ w ∈ s, (-1 : ℤ)^w.card * offset (u w) = j := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [card_empty,Nat.cast_zero,abs_nonpos_iff] at h
    exact ⟨0,by simp [h]⟩
  | @insert w s hw ih =>
    rw [card_insert_of_notMem hw,Nat.cast_add,Nat.cast_one] at h
    let b := if j < 0 then (-1:ℤ) else if 0 < j then (1:ℤ) else 0
    obtain ⟨t,ht⟩ := offset_target w.card b (by unfold b; split_ifs <;> decide)
    have ha : |j-b| ≤ (s.card : ℤ) := by
      rw [abs_le] at h ⊢
      unfold b
      split_ifs <;> omega
    obtain ⟨u,hu⟩ := ih (j-b) ha
    refine ⟨Function.update u w t,?_⟩
    rw [sum_insert hw,Function.update_self,ht]
    have he (v : Word k) (hv : v ∈ s) : Function.update u w t v = u v :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    rw [sum_congr rfl (fun v hv => congrArg (fun a => (-1 : ℤ)^v.card * offset a) (he v hv)),hu]
    abel

lemma carry (ξ : Word k → ZMod p) (hz : alt ξ = 0) :
    ∃ j : ℤ, |j| ≤ (univ : Finset (Word k)).card ∧
      (∑ w, (-1 : ℤ)^w.card * (ξ w).val) = (p:ℤ)*j := by
  have h0 : ((↑(∑ w, (-1 : ℤ)^w.card * (ξ w).val) : ZMod p)) = 0 := by
    simpa only [alt,zsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_zmod_val] using hz
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  refine ⟨j,?_,hj⟩
  have hp : 0 < (p:ℤ) := by exact_mod_cast NeZero.pos p
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,← hj]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [abs_of_pos hp,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun w _ => ?_
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact Int.ofNat_le.mpr (ξ w).val_lt.le

lemma assign (ξ : Word k → ZMod p) (hz : alt ξ = 0) :
    ∃ u : Word k → ZMod 3, alt (liftFreq ξ u) = 0 := by
  obtain ⟨j,hj,he⟩ := carry ξ hz
  obtain ⟨u,hu⟩ := offset_sum (univ : Finset (Word k)) (-j) (by rwa [abs_neg])
  refine ⟨u,?_⟩
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hr := congrArg (fun n : ℤ => (n:ℝ)) he
  have hs := congrArg (fun n : ℤ => (n:ℝ)) hu
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast,Int.cast_neg] at hr hs
  simp only [alt, liftFreq, zsmul_eq_mul, mul_add, ← mul_div_assoc,
    sum_add_distrib, ← sum_div, hr, hs, mul_div_cancel_left₀ _ hp,add_neg_cancel]

#print axioms assign
end Cyclic.Orders.Fibre
end
