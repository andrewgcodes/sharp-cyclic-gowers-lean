import OrdersShortExactFourBudget

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace FlagBasis
open Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
variable {P Q : E →ₗ[ℝ] E} {s t : List ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {D R : ℝ}

def Ratios (s : List ℝ) (R : ℝ) : Prop := s.Pairwise (fun x y => x ≤ R*y)

lemma Flag.join {Y : E →ₗ[ℝ] E} (h : Flag Λ Y (s++t))
    (hR : 1 ≤ R) (hd : 1 ≤ D) (hr : Ratios (s++t) R)
    (hs : ∀ {L : Submodule ℤ E} {U}, Flag L U s → Ratios s R → Has L U s D R)
    (ht : ∀ {L : Submodule ℤ E} {U}, Flag L U t → Ratios t R → Has L U t D R) :
    Has Λ Y (s++t) (((s++t).length+1:ℕ)*D) R := by
  obtain ⟨P,Q,hP,hQ,rfl⟩ := h.split
  obtain ⟨ha,hb,hcross⟩ := List.pairwise_append.mp hr
  obtain ⟨ι,_,a,ha'⟩ := hs hP ha
  obtain ⟨κ,_,b,hb'⟩ := ht hQ hb
  obtain ⟨l⟩ := a.lift_exists b
  exact ⟨_,_,l.join,l.budget ha' hb' hP.contract hQ.positive hcross hd hR⟩

theorem Flag.divide (h : Flag Λ P s) (hr : Ratios s R) (hR : 1 ≤ R)
    (d : ℕ) {q : ℕ} (hd : s.length ≤ d) (hq : s.length ≤ 2^q) :
    Has Λ P s (((d:ℝ)+1)^q) R := by
  induction q generalizing Λ P s with
  | zero =>
    rw [pow_zero] at hq ⊢
    cases h with
    | nil => exact .nil _ _ _
    | step p _ tail =>
      cases tail with
      | nil => exact .one p le_rfl hR
      | step => simp at hq
  | succ q ih =>
    have he : ∃ a b : List ℝ, s = a++b ∧ a.length ≤ 2^q ∧ b.length ≤ 2^q := by
      refine ⟨s.take (2^q),s.drop (2^q),(List.take_append_drop ..).symm,
        by simp,?_⟩
      rw [List.length_drop]
      rw [pow_succ] at hq
      omega
    obtain ⟨a,b,rfl,ha,hb⟩ := he
    have hd' := hd
    rw [List.length_append] at hd'
    have h₁ : 1 ≤ ((d:ℝ)+1)^q := one_le_pow₀ (by simp)
    obtain ⟨ι,inst,c,hc⟩ := h.join hR h₁ hr (fun h r => ih h r (by omega) ha)
      (fun h r => ih h r (by omega) hb)
    refine ⟨ι,inst,c,hc.mono (by positivity) (by positivity) ?_⟩
    rw [pow_succ',Nat.cast_add,Nat.cast_one]
    gcongr

lemma Flag.some_block (h : Flag Λ P s) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Block Λ P ι), Fintype.card ι = s.length := by
  induction h with
  | nil L =>
    obtain ⟨_,_,a,h⟩ := Has.nil L 1 1
    exact ⟨_,_,a,h.card⟩
  | step p _ _ ih =>
    obtain ⟨ι,inst,a,ha⟩ := Has.one p (le_refl 1) (le_refl 1)
    obtain ⟨κ,inst',b,hb⟩ := ih
    obtain ⟨l⟩ := a.lift_exists b
    exact ⟨_,_,l.join,by rw [Fintype.card_sum,ha.card,hb];simp [add_comm]⟩

#print axioms Flag.divide
end FlagBasis
end Cyclic.Orders.NearFour.Exact
end
