import OrdersGowersNormalizeDefs
import GowersExtraction

/-! For small moduli the orbit runs at speed 1/N, independently of
the frequency. This also gives the constant character least period N. -/
noncomputable section
namespace Cyclic.Orders.Normalization
open Nil Gowers
open Nil.Transfer (circle)
open Control.Period (phase_norm phase_step)
set_option autoImplicit false
variable {N k : ℕ}

lemma circle_decoder (hk : 2 ≤ k+1) {a : ℕ} (ha : a ≤ 16) :
    (circle (k+1) hk).Decoder 1 (2^7) (fun x => e ((a:ℝ) * x 0)) := by
  apply (circle (k+1) hk).decoder_of_steps (by norm_num) (fun x => (phase_norm _).le)
  · intro x b hb
    obtain ⟨j,hj⟩ := hb 0
    change e ((a:ℝ) * (x 0 + b 0)) = e ((a:ℝ) * x 0)
    rw [mul_add,hj]
    simpa only [Int.cast_mul,Int.cast_natCast] using e_int ((a:ℝ)*x 0) ((a:ℤ)*j)
  intro b x
  change ‖e ((a:ℝ) * (b 0 + x 0)) - e ((a:ℝ) * x 0)‖ ≤ _
  have he (u v : ℝ) : e (u+v) = e u * e v := by
    rw [e,e,e,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [mul_add,he,← sub_one_mul,norm_mul,phase_norm,mul_one]
  apply (phase_step _).trans
  rw [norm_mul,Real.norm_natCast,← mul_assoc]
  have h : (a:ℝ) ≤ 16 := by exact_mod_cast ha
  exact mul_le_mul (by linarith) (norm_le_pi_norm _ _) (by positivity) (by norm_num)

lemma circle_pow (hk : 2 ≤ k+1) (N n : ℕ) (i : Fin 1) :
    (circle (k+1) hk).pow (fun _ => 1/(N:ℝ)) n i = n/(N:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (circle (k+1) hk).pow (fun _ => 1/(N:ℝ)) n i + 1/(N:ℝ) = _
    rw [ih,Nat.cast_succ,add_div]

theorem small [NeZero N] (hk : 1 ≤ k) (hN : N < 16) (a : ZMod N) :
    Tracked k 7 (chi a) := by
  have hk' : 2 ≤ k+1 := by omega
  have hpos : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine ⟨1,by decide,circle (k+1) hk',rfl,(Fibre.chart_circle hk').mono (by norm_num),
    (fun _ => 1/(N:ℝ)),?_,?_,_,circle_decoder hk' (a := a.val) (a.val_lt.trans hN).le,?_⟩
  · intro i
    exact ⟨1, by rw [circle_pow,div_self hpos.ne',Int.cast_one]⟩
  · intro i hi hil hi'
    obtain ⟨z,hz⟩ := hi' 0
    rw [circle_pow] at hz
    have hz₀ : (0:ℝ) < z := hz ▸ div_pos (Nat.cast_pos.mpr hi) hpos
    have hz₁ : (z:ℝ) < 1 := hz ▸ (div_lt_one hpos).mpr (Nat.cast_lt.mpr hil)
    have h₀ : 0 < z := by exact_mod_cast hz₀
    have h₁ : z < 1 := by exact_mod_cast hz₁
    omega
  intro x
  rw [Model.orbit,circle_pow,chi_val,mul_div_assoc]

#print axioms small
end Cyclic.Orders.Normalization
end
