import OrdersJointPrime

/-! Keep the actual stable chart and its affine substitution
when passing from a symmetric relation to the quadratic
factor. The bit cost and chart width have different orders. -/
noncomputable section
namespace Cyclic.Orders.Joint.Seed
open Finset Gowers
open NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p d r A B n m : ℕ}


def Quadratic (M L : ℕ) (g : ZMod p → ℂ) : Prop :=
  Bdd g ∧ ∃ r ≤ M, ∃ (u : ZMod p → NearFour.Vec r) (w : ZMod p → ℂ)
      (T : NearFour.Vec r →ₗ[ℝ] NearFour.Vec r →ₗ[ℝ] ℝ) (φ : ZMod p →+ ZMod p),
    Stable ((2:ℝ)^L) u w ∧ ∀ x, g x = w (φ x) * e (T (u (φ x)) (u (φ x)))

lemma Quadratic.enlarge {g : ZMod p → ℂ} (h : Quadratic m n g)
    (hm : m ≤ A) (hn : n ≤ B) : Quadratic A B g := by
  obtain ⟨hb,l,hl,u,w,T,φ,hs,he⟩ := h
  exact ⟨hb,l,hl.trans hm,u,w,T,φ,hs.mono (pow_le_pow_right₀ (by norm_num) hn),he⟩

theorem quadratic_chart [Fact (Nat.Prime p)] (hA : 1 ≤ A) (hn : 2 ≤ n)
    (hp : max 3 (2^(40*(A*n))) ≤ p) (hd : d ≤ A*n^2) (hr : r ≤ A*n^2)
    {f : ZMod p → ℂ} {U : Fin d → ZMod p} {v : Fin r → ZMod p} {b : Fin r → ℤ}
    (hf : Bdd f) (hs : SymmetricData (A*n) f U v b) :
    ∃ g, Quadratic ((A+1)*n^2) (25004*A*n) g ∧ eps (5*(A*n)) ≤ corr f g := by
  have hL : 2 ≤ A*n := hn.trans (Nat.le_mul_of_pos_left _ hA)
  have hp₂ : (2:ZMod p) ≠ 0 := by
    have h := (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using h
  have hm : d+1 ≤ 2^(10*(A*n)) :=
    (Integration.count hA hn hd).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨V,w,T,hw,he⟩ := Integration.signal hL hm (Integration.count hA hn hr)
    (le_of_max_le_right hp) hp₂ hf hs
  have hD : d+1 ≤ (A+1)*n^2 := by rw [add_mul,one_mul]; nlinarith
  rw [← mul_assoc 25004 A n] at hw
  let φ := AddMonoidHom.mulLeft ((2:ZMod p)⁻¹)
  let u := CenterGuard.tuple V
  let g := fun x => w (φ x) * e (T (u (φ x)) (u (φ x)))
  refine ⟨g,⟨?_,d+1,hD,u,w,T,φ,hw,fun _ => rfl⟩,he.trans_eq ?_⟩
  · intro x
    unfold g
    rw [norm_mul,Control.Period.phase_norm,mul_one]
    exact hw.2.2.1 _
  unfold corr
  apply congrArg norm
  refine Fintype.expect_equiv (Equiv.mulLeft₀ 2 hp₂) _ _ fun y => ?_
  have hinv : φ (2*y) = y := inv_mul_cancel_left₀ hp₂ y
  change _ = f (2*y)*g (2*y)
  simp only [g,hinv,u]

#print axioms Quadratic.enlarge
#print axioms quadratic_chart

end Cyclic.Orders.Joint.Seed
end
