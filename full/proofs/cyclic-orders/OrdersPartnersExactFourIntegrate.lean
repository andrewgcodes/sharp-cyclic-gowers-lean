import OrdersPartnersExactFourIntegrateSignal

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Gowers
open Sharp (eps)
open Integration (signal)
open Control.Period (phase_norm)

lemma Integration.count {a n d : ℕ} (ha : 1 ≤ a) (hn : 2 ≤ n) (hd : d ≤ a*n^2) :
    d+1 ≤ 2^(3*(a*n)) := by
  have ht : a*n^2 ≤ (a*n)^2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) a)
  have hm : d ≤ 2^(a*n*2) := (hd.trans ht).trans (by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hpos := hn.trans (Nat.le_mul_of_pos_left n ha)
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) (by omega : a*n*2+1 ≤ 3*(a*n)))
  rw [pow_succ, mul_two]
  exact Nat.add_le_add hm Nat.one_le_two_pow

/-- A final affine substitution undoes the dilation used to integrate
the symmetric congruence. The weight and quadratic phase share a chart. -/
theorem integrate : Integrate := by
  intro a ha
  obtain ⟨C,hC,H⟩ := quadratic_block (25004*a) (by omega)
  refine ⟨C+5*a,by omega,?_⟩
  intro n hn
  refine ⟨max 3 (2^(40*(a*n))),?_⟩
  intro p _ hp d r hd hr f U A b hf hs
  have hL : 2 ≤ a*n := hn.trans (Nat.le_mul_of_pos_left _ ha)
  have hp₂ : (2:ZMod p) ≠ 0 := by
    have h := (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using h
  have hm : d+1 ≤ 2^(10*(a*n)) :=
    (Integration.count ha hn hd).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨V,w,T,hw,he⟩ := signal hL hm (Integration.count ha hn hr)
    (le_of_max_le_right hp) hp₂ hf hs
  have hD : d+1 ≤ 25004*a*n^2 := by
    calc
      _ ≤ (a+1)*n^2 := by rw [add_mul,one_mul];nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [← mul_assoc 25004 a n] at hw
  let φ := AddMonoidHom.mulLeft ((2:ZMod p)⁻¹)
  let g := fun x => w (0+φ x) * e (T (CenterGuard.tuple V (0+φ x)) (CenterGuard.tuple V (0+φ x)))
  have hblock : Block (C*n^2) (C*n) g := H hn hD hw T 0 φ
  refine ⟨g,hblock.mono (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)),?_,?_⟩
  · intro x
    unfold g
    rw [norm_mul,phase_norm,mul_one]
    exact hw.2.2.1 _
  refine (ProductKernel.eps_antitone
    (by rw [add_mul, mul_assoc 5];omega : 5*(a*n) ≤ (C+5*a)*n)).trans (he.trans_eq ?_)
  unfold corr
  apply congrArg norm
  refine Fintype.expect_equiv (Equiv.mulLeft₀ 2 hp₂) _ _ fun y => ?_
  have hinv : 0 + φ (2*y) = y := by
    rw [zero_add]
    exact inv_mul_cancel_left₀ hp₂ y
  change _ = f (2*y)*g (2*y)
  unfold g
  rw [hinv]

#print Integrate
#print axioms integrate

end Cyclic.Orders.NearFour.Exact
end
