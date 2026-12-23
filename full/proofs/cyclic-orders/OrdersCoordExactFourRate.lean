import OrdersCoordExactFourPack

/-! Keep the passive lift and block costs on the larger dyadic scale
while the state maps, rank, and small-shift thresholds stay on the
original scale. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Grid
open Sharp (eps)
set_option autoImplicit false
variable {A J t m r h u q p : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {D D' T W K U : ℝ}

lemma block_budget (hU : 4 ≤ U) (hD : 0 ≤ D) (hD' : 0 ≤ D')
    (hd : D ≤ U) (hd' : D' ≤ U) (hq : (q:ℝ) ≤ U)
    (ht : T ≤ U) (hw : 1 ≤ U*W) :
    2*D*((q:ℝ)*(4+(q:ℝ)*(4*D'))+1+T) ≤ U^9*W := by
  have h0 : 0 ≤ U := by linarith
  have h1 : 1 ≤ U := by linarith
  have hx : (q:ℝ)*(4*D') ≤ U^3 := by
    refine le_trans ?_ (show U*(U*U) = U^3 by ring).le
    gcongr
  have hy : 4+(q:ℝ)*(4*D') ≤ U^4 := by
    have hh := le_self_pow₀ h1 (by decide : (3:ℕ) ≠ 0)
    rw [show 4=3+1 from rfl,pow_succ]
    nlinarith
  have hz : (q:ℝ)*(4+(q:ℝ)*(4*D'))+1+T ≤ U^6 := by
    have hh : (q:ℝ)*(4+(q:ℝ)*(4*D')) ≤ U^5 := by
      rw [show 5=4+1 from rfl,pow_succ']
      exact mul_le_mul hq hy (by positivity) h0
    have hle := le_self_pow₀ h1 (by decide : (5:ℕ) ≠ 0)
    rw [show 6=5+1 from rfl,pow_succ]
    nlinarith
  calc
    _ ≤ (U*U) * U^6 := mul_le_mul_of_nonneg_left hz (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hd hD h0) (by positivity))
    _ = U^8 := by ring
    _ ≤ U^8*(U*W) := le_mul_of_one_le_right (by positivity) hw
    _ = _ := by ring

lemma shift_budget (hK : 4 ≤ K) (hD : 0 ≤ D) (hd : D ≤ K) (hw : 1 ≤ K*W)
    (hW : 0 < W) : 2*D/W*(K^10)⁻¹ < 1 := by
  have h0 : 0 < K := by linarith
  rw [← div_eq_mul_inv,div_lt_one (by positivity),div_lt_iff₀ hW]
  calc
    _ ≤ K*K := mul_le_mul (by linarith) hd hD h0.le
    _ < K^9 := by
      rw [← sq]
      exact pow_lt_pow_right₀ (by linarith) (by decide)
    _ ≤ K^9*(K*W) := le_mul_of_one_le_right (by positivity) hw
    _ = _ := by ring

lemma scales {J n : ℕ} (z : ℕ) :
    ((2:ℝ)^(J*n))^z = 2^(z*J*n) := by rw [← pow_mul]; congr 1; ring

theorem finish (F : System (lattice γ χ) h D) (C : Cut m r h u T)
    (hY : C.Y = F.omitLong W) (G : System (C.projected γ χ) q D')
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hW : 0 < W) (hhalf : W < 1/2)
    (hi : ∀ v, Coord.integral v → Coord.integral (C.b v))
    (hb : ∀ v, ‖C.b v‖ ≤ (2:ℝ)^(J*t^8)*‖v‖)
    (h4 : 4 ≤ (2:ℝ)^(J*t^8)) (ht : 2 ≤ t)
    (h₀ : D ≤ (2:ℝ)^(J*t^8)) (h₁ : D' ≤ (2:ℝ)^(J*t^8))
    (h₂ : (q:ℝ) ≤ 2^(J*t^8)) (h₃ : 1 ≤ (2:ℝ)^(J*t^8)*W)
    (h₄ : T ≤ (2:ℝ)^(J*t^10)) (h₅ : h ≤ 2^(J*t^10)) :
    Nonempty (Projection γ χ u q ((2:ℝ)^(10*J*t^8)) W (2^(10*J*t^10))) := by
  let K := (2:ℝ)^(J*t^8)
  let U := (2:ℝ)^(J*t^10)
  have hKU : K ≤ U := pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have hu : 4 ≤ U := h4.trans hKU
  have hle : K ≤ K^10 := le_self_pow₀ (by change 4 ≤ K at h4; linarith) (by decide)
  have hwide : 1 ≤ U*W := h₃.trans (mul_le_mul_of_nonneg_right hKU hW.le)
  have hm : h * 2^(9*J*t^10) ≤ 2^(10*J*t^10) := by
    refine (Nat.mul_le_mul_right _ h₅).trans_eq ?_
    rw [← pow_add]; congr 1; ring
  have hcost := block_budget hu hD hD' (h₀.trans hKU) (h₁.trans hKU) (h₂.trans hKU) h₄ hwide
  rw [← scales]
  refine assemble F C hY G hD hD' (by positivity) hW hhalf hi
    (fun v => (hb v).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg v)))
    (shift_budget h4 hD h₀ h₃ hW) (h₁.trans hle) (h₂.trans hle) (by positivity) hm ?_
  push_cast
  simpa only [U,scales] using hcost

#print axioms finish
end Cyclic.Orders.NearFour.Exact.Grid
