import OrdersGoals
import OrdersControlTransferFinite

/-! At order two a circle realizes a large Fourier coefficient, and
a nontrivial character excludes dimension zero. -/
noncomputable section
namespace Cyclic.Orders.Goal
open Nil.Transfer Gowers
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem exact_upper_two : ExactUpper 2 := by
  refine ⟨2,fun _ => 8,by decide,fun _ => by norm_num,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨a,ha⟩ := U2_correlation hf
  have hc : (δ/2)^2 ≤ corr f (chi (-a)) := by
    have he := (pow_le_pow_left₀ (by positivity : 0 ≤ δ/2)
      ((div_le_self hδ.le (by norm_num : (1:ℝ) ≤ 2)).trans hu) 2).trans ha
    simpa only [corr,chi_neg_left,hat] using he
  obtain ⟨d,hd,G,hk,hg,g,hp,F,L,hL,hb,hl,hw,he⟩ :=
    (character (s := 2) (D := 1) le_rfl le_rfl le_rfl (-a)).realize (by norm_num) hc
  refine ⟨d,?_,G,hk,hg,g,hp,by simp,F,L,hL,hb,hl,hw,by simp,he⟩
  norm_num
  exact_mod_cast (by omega : d ≤ 2)

theorem periodic_lower_two : PeriodicLower 2 := by
  refine ⟨1,zero_lt_one,?_⟩
  intro δ _ hu
  refine ⟨fun p _ => chi (1 : ZMod p),fun p _ x => (norm_chi _ x).le,?_⟩
  intro L η hη
  refine ⟨2,?_⟩
  intro p _ hp _
  refine ⟨(by linarith : δ ≤ 1).trans_eq (U_chi le_rfl (1 : ZMod p)).symm,?_⟩
  intro d G _ _ a _ F _ _ hcorr
  have hd : 1 ≤ d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    have ha (x : ZMod p) : a^x.val = 1 :=
      G.ofVec.symm.injective (Subsingleton.elim _ _)
    have : Fact (Nat.Prime p) := ⟨hp⟩
    simp only [ha,← Finset.expect_mul,chi_expect,if_neg one_ne_zero,zero_mul,norm_zero] at hcorr
    exact hη.not_ge hcorr
  simpa using (show (1:ℝ) ≤ d by exact_mod_cast hd)

#print axioms exact_upper_two
#print axioms periodic_lower_two
end Cyclic.Orders.Goal
end
