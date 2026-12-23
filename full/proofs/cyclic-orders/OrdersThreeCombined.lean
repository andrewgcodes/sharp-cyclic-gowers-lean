import OrdersThreeQuotient

/-! The simultaneous normalized third-order
statement in the current ordered model. One extra clock
gives the least period, uniformly in the modulus. -/
noncomputable section
namespace Cyclic.Orders.Joint.Three
open Nil (Model Vec axis integral)
open Nil.Balance
open U3
open scoped Classical ComplexConjugate NNReal BigOperators
set_option autoImplicit false
variable {d s : ℕ}
open Gowers Finset
variable {N : ℕ} [NeZero N]


theorem before_clock : Goal.WithoutLeast 3 1 true := by
  obtain ⟨C,hC,H₀⟩ := U3.upper_of_prime U3.prime_case
  refine ⟨3*C,fun _ => 1,by omega,fun _ => le_rfl,?_⟩
  intro N _ δ hδ f hf hu
  have h1 := hu.trans (Gowers.U_one_bound 3 hf)
  obtain ⟨D,hD,d,hd,g,hg,F,A,L,hA,hL,hs,hF,hcorr⟩ := H₀ N δ hδ h1 f hf hu
  obtain ⟨U,hb,hl,hw,he⟩ := sample (N:=N) hL hF g
  refine ⟨3*d,?_,current d,rfl,current_realized d,(current d).ofVec g.pack,
    ((current d).linear_iff _).mp (current_linear hg),U,⟨L,hL⟩,?_,?_,hl,hw,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_mul,pow_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hd).trans hD) (Nat.cast_nonneg _)
  · change L ≤ 1
    exact (le_add_of_nonneg_left hA).trans hs
  · exact fun x => (hb x).trans ((le_add_of_nonneg_right hL).trans hs)
  · exact fun _ x => (add_le_add (hb x) le_rfl).trans hs
  simp only [he]
  exact (pow_le_pow_of_le_one (by positivity : 0 ≤ δ/2) (by linarith) (by omega : C ≤ 3*C)).trans hcorr

theorem combined_three : Goal.Combined 3 :=
  Goal.WithoutLeast.target (s:=3) (by decide) before_clock

#print axioms before_clock
#print axioms combined_three

end Cyclic.Orders.Joint.Three
end
