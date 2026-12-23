import OrdersNoiseScaleRadii

/-! Concrete parameters for the overlap iteration.
The sample length depends on the comparison exponent alone.
The price weights the shared and private ranks differently. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I Ω α : Type} [AddCommGroup G]
variable {d e q r n m B M R T k s : ℕ} {J L : ℝ}
open NearFour.Metric (Close)
variable {π : Vec r →+ G} {H : ℝ}
variable {A D b t : ℕ}


lemma tune (b A : ℕ) (hb : 1 ≤ b) :
    ∃ D C N : ℕ, 1 ≤ C ∧ ∀ {n t d e : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
      d ≤ A*n^3 → e ≤ A*n^4 →
      ∃ T R : ℕ, ∃ L : ℝ, R ≤ D*n ∧
      Tuning d e (8*b) (2^(A*n)) (2^n) (2^n) T R L ↑(C*n*(1+e+d*t)) := by
  let D := (2*(8*b)+4)+A+2
  let F := Mask.factor D A
  have hf : 2 ≤ F := by unfold F Mask.factor;omega
  obtain ⟨N,hN⟩ := Wide.duration D (A+1)
  refine ⟨D,D+F*D+F+1,N,by omega,?_⟩
  intro n t d e hN' ht htn hnt hd he
  have hn : 1 ≤ n := by omega
  let R := n*(2*(8*b)+4)+A*n
  have hR : R+2 ≤ D*n := by
    unfold R D
    rw [add_mul,add_mul,mul_comm n (2*(8*b)+4)]
    omega
  refine ⟨_,R,↑(F*t),by omega,Nat.one_le_two_pow,horizon n (8*b) A,?_,?_,le_rfl,?_,?_⟩
  · have hd' : d ≤ (A+1)*n^3 := hd.trans (Nat.mul_le_mul_right _ (by omega))
    have he' : e+1 ≤ (A+1)*n^4 := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add he (one_le_pow₀ hn)
    have hh := hN hN' hn hd' he'
    have h' : ((R:ℝ)+2)*(d+e)+slack ≤ ↑(D*n*(d+(e+1))) := by
      have hh' : (R:ℝ)+2 ≤ (↑(D*n):ℝ) := by exact_mod_cast hR
      rw [Nat.cast_mul (D*n),Nat.cast_add d (e+1),Nat.cast_add e 1,Nat.cast_one]
      linarith only [slack_le,hh',mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (d:ℝ)+e),
        show 0 ≤ (R:ℝ) by positivity]
    apply h'.trans_lt
    rw [slack,← mul_div_assoc,mul_one,lt_div_iff₀ (by norm_num)]
    exact_mod_cast hh
  · exact_mod_cast hf.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < t))
  · have hh : (R:ℝ)+2 ≤ (↑(D*n):ℝ) := by exact_mod_cast hR
    apply le_trans _ (Wide.contract (D:=D) hb ht hnt hd)
    change _ ≤ ((↑(D*n):ℝ)*d+slack)/((↑(F*t):ℝ)^(8*b)) + 6*slack
    gcongr
  · have hx := Mask.price (e:=e) (d:=d) (F:=F) htn hR
    have hh : (1:ℝ) ≤ ↑(n*(1+e+d*t)) := by
      exact_mod_cast (show 1 ≤ n*(1+e+d*t) from hn.trans (Nat.le_mul_of_pos_right _ (by omega)))
    rw [Nat.add_mul (D+F*D+F),one_mul,Nat.add_mul,Nat.cast_add _ (n*(1+e+d*t))]
    linarith only [hx,slack_le,hh]

#print axioms tune

end Cyclic.Orders.Joint.Smoothed
end
