import SharpShortTwistInput

/-! From a twisted four-cube to a measurable positive signed slice with
thick fibres along a subtorus satisfying all prescribed constraints. -/
noncomputable section
namespace Cyclic.Sharp.Thick
open MeasureTheory Finset
open scoped Classical ENNReal
set_option autoImplicit false

theorem twisted_popular : TwistedStatement := by
  obtain ⟨a,ha,H⟩ := twisted_input
  obtain ⟨c,_,P⟩ := popular
  refine ⟨a+c*a,by omega,?_⟩
  intro d m n r M f T V hn hr hM hf hu hs hle ht hT hmix
  obtain ⟨D,hD,hl,hsize,hN,hcount,hsg⟩ := H M f T hn hr hM hf hu hs hle ht hT hmix
  have hn' : 2 ≤ a*n := hn.trans (Nat.le_mul_of_pos_left _ ha)
  obtain ⟨U,hVU,hrank,haxes,hU⟩ := P M D V hn' hD hl hsize hM hN hcount
  have he : (a+c*a)*n = a*n+c*(a*n) := by rw [add_mul,mul_assoc]
  have h₁ : c*(a*n) ≤ (a+c*a)*n := by rw [he]; omega
  have h₂ : a*n ≤ (a+c*a)*n := by rw [he]; omega
  refine ⟨U,hVU,hrank.trans (Nat.add_le_add_right (Nat.add_le_add_right h₁ _) _),haxes,?_⟩
  intro u
  obtain ⟨A,e,hpres,hsymm,hker,hbase,B,hBD,hB,hfin,hlo,hhi,hfib⟩ := hU u
  refine ⟨A,e,hpres,hsymm,hker,hbase,B,hB,hfin,(eps_antitone h₁).trans hlo,
    hhi.trans (pow_le_pow_right₀ (by norm_num) h₂),?_,fun y =>
      (hfib y).imp_right ((eps_antitone h₁).trans ·)⟩
  rw [he,Star.eps_product]
  exact (mul_le_mul_of_nonneg_left hlo (eps_positive _).le).trans (hsg B hBD hB)

#print axioms twisted_input
#print axioms twisted_popular
end Cyclic.Sharp.Thick
end
