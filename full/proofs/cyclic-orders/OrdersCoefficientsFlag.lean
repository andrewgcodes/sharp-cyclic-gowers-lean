import OrdersCoefficientsFlagChoose
import OrdersCoefficientsFlagRate
import OrdersShortFlagObsOps
import OrdersRectFlagDefs

/-! A common translate and the all-ones corner yield an ordinary
derivative with popular fourth mass in one enlarged integral box. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false
open NearFour

theorem chosen_corner (r : ℕ) (hr : 2 ≤ r) (hm : MaskTheorem r) : ChosenCorner r := by
  intro A hA
  obtain ⟨M,hM,hm⟩ := hm
  let D := Shift.rate A M r
  let C := Shift.total A M r
  obtain ⟨hCM,hCO,hCL,hCE⟩ := Shift.dominate A M r
  refine ⟨C,hM.trans hCM,?_⟩
  intro t ht
  have hn : 2 ≤ A*t^2 :=
    (ht.trans (Nat.le_self_pow (by decide) _)).trans (Nat.le_mul_of_pos_left _ hA)
  have hAD : A ≤ D := by unfold D Shift.rate; omega
  have hMD : M*A ≤ D := by unfold D Shift.rate; omega
  have hDC : D ≤ C := le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 25)) hCL
  have h₁ := Nat.mul_le_mul_right (t^2) hAD
  have h₂ : M*(A*t^2) ≤ D*t^2 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hMD
  obtain ⟨R,hR⟩ := hm (A*t^2) hn
  refine ⟨R,?_⟩
  intro p m d hp hRp hd f U Z y P L E ξ V hf ho hξ
  obtain ⟨I,_,_,Q,k,V',S,F,hQ,hobs,hk,hS,hFE,hF,hMass⟩ := hR hRp ho
  obtain ⟨hdim,hsize⟩ := Shift.size hr ht hd hk
  have hhit (h) (hh : F h) : eps (D*t^2) ≤ ‖hat (der f h) (ξ h)‖ ∧
      InBox V (D*t^2) (ξ h - (rounded U (L h) + ∑ _i : Fin r, (0 : ZMod p))) := by
    obtain ⟨ha,hb⟩ := hξ h (hFE h hh)
    simp only [sum_const_zero,add_zero]
    exact ⟨(eps_le h₁).trans ha,box_mono hb h₁⟩
  obtain ⟨i,c,h⟩ := choose_fourth (Γ := fun h => rounded U (L h)) (ξ := ξ)
    (by omega : 1 ≤ r) (hn.trans h₁) hsize hf hQ (fun _ _ => 0) (fun _ _ _ => rfl)
    ((eps_le h₂).trans hF) hhit (fun h hh => (eps_le h₂).trans (hMass h hh))
    (fun ν hν => box_mono (hS ν hν) h₂)
  refine ⟨fun x => Q i univ (x+c),d+k,Fin.append V V',fun x => hQ i univ (x+c),
    (hobs i univ |>.translate c).mono hCM ?_ (h₂.trans (Nat.mul_le_mul_right _ hDC)),
    hdim.trans (Nat.mul_le_mul_right _ hDC),?_⟩
  · rw [mul_pow,← pow_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ hCO
  · have h₃ : 7*2^r*(D*t^2) ≤ C*t^2 := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hCE
    have h₄ : 25*(D*t^2) ≤ C*t^2 := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hCL
    apply le_trans ((eps_le h₃).trans h)
    refine expect_le_expect fun h _ => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    exact fun _ hν => mem_filter.mpr ⟨mem_univ _,box_mono (mem_filter.mp hν).2 h₄⟩

#print axioms chosen_corner
end Cyclic.Orders.Flag
end
