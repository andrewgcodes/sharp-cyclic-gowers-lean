import SharpGowersDefs
import SharpPartnersDefs
import SharpShortDefs

/-! The analytic selections are applied on one and the same grid.
The grid threshold may depend on the support, but not on the coefficients. -/
noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
namespace Assembly

def GoodCuts : Prop :=
  ∀ {d : ℕ} (S : Finset (Z d)), ∃ P : ℕ, ∀ (p : ℕ) [NeZero p],
    Nat.Prime p → P ≤ p → clear p S ∧ Cuts p S

lemma mono_eps {a b : ℕ} (h : a ≤ b) : eps b ≤ eps a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma grow {a n : ℕ} (ha : 1 ≤ a) (hn : 2 ≤ n) : 2 ≤ a*n :=
  hn.trans (Nat.le_mul_of_pos_left _ ha)

theorem finite_four (hcut : GoodCuts) (h₂ : Select.Second) (h₁ : Select.First)
    (hfib : Partners.Fibre) : FiniteRank 4 2 := by
  obtain ⟨a,ha,h₂⟩ := h₂
  obtain ⟨b,hb,h₁⟩ := h₁
  obtain ⟨r,hw⟩ := hfib
  refine ⟨a + b*a + r*(b*a),?_⟩
  intro n hn d S
  obtain ⟨P,hP⟩ := hcut S
  refine ⟨P,?_⟩
  intro p _ hp hP' c hc hu
  obtain ⟨hcl,hd⟩ := hP p hp hP'
  obtain ⟨X,hX,hx,hA⟩ := h₂ hn S c hcl hc hu
  obtain ⟨A,ha',hB⟩ := hd X hX
  obtain ⟨Y,hY,hy,hb'⟩ := h₁ (grow ha hn) S c hcl hc A (hA A ha')
  obtain ⟨B,hk,T,hT,ht,hW⟩ := hB Y hY
  obtain ⟨W,hr,hm⟩ := hw (grow hb (grow ha hn)) S c A B T hc hcl hT ht (hb' B hk)
  refine ⟨_,filter_subset _ _,(hW W).trans ?_,(mono_eps ?_).trans hm⟩
  · have ht' : n ≤ n^2 := Nat.le_self_pow (by decide) n
    rw [add_mul,add_mul]
    apply add_le_add (add_le_add hx (hy.trans _)) (hr.trans _)
    · rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ ht'
    · rw [← Nat.mul_assoc b,← Nat.mul_assoc r]
      exact Nat.mul_le_mul_left _ ht'
  · rw [← Nat.mul_assoc b,← Nat.mul_assoc r]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem finite_three (hcut : GoodCuts) (h₁ : Select.First)
    (hfib : Partners.Fibre) : FiniteRank 3 1 := by
  obtain ⟨b,hb,h₁⟩ := h₁
  obtain ⟨r,hw⟩ := hfib
  refine ⟨b*8 + r*(b*8),?_⟩
  intro n hn d S
  obtain ⟨P,hP⟩ := hcut S
  refine ⟨P,?_⟩
  intro p _ hp hP' c hc hu
  obtain ⟨hcl,hd⟩ := hP p hp hP'
  let f := synth p S c
  have hs : eps (8*n) ≤ 𝔼 z, Gowers.U 2 (Gowers.delta z f)^4 := by
    have h := Gowers.U_succ (d := 2) (by decide) f
    change Gowers.U 3 f ^ 8 = 𝔼 z, Gowers.U 2 (Gowers.delta z f)^4 at h
    rw [← h,eps,Nat.mul_comm,pow_mul,← one_pow 8 (M := ℝ),← div_pow]
    exact pow_le_pow_left₀ (by unfold eps; positivity) hu _
  let I := AddMonoidHom.id (Grid p d)
  obtain ⟨Y,hY,hy,hk⟩ := h₁ (grow (by decide : 1 ≤ 8) hn) S c hcl hc I hs
  obtain ⟨A,_,hB⟩ := hd ∅ (empty_subset _)
  obtain ⟨B,hAB,T,hT,ht,hW⟩ := hB Y hY
  obtain ⟨W,hr,hm⟩ := hw (grow hb (grow (by decide : 1 ≤ 8) hn)) S c I (A.comp B) T
    hc hcl hT ht (hk _ hAB)
  refine ⟨_,filter_subset _ _,(hW W).trans ?_,(mono_eps ?_).trans hm⟩
  · have hz : rank (∅ : Finset (Z d)) = 0 := by simp [rank]
    rw [hz,zero_add,pow_one,add_mul]
    simpa only [Nat.mul_assoc] using Nat.add_le_add hy hr
  · rw [← Nat.mul_assoc b,← Nat.mul_assoc r]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

#print axioms finite_four
#print axioms finite_three
end Assembly
end Cyclic.Sharp
