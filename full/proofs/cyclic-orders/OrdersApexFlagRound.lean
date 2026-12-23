import OrdersApexFlagScale
import OrdersDescentFlagDefs
import OrdersGowersExactFourRound

/-! Three error estimates in turns suffice before testing positive
Fourier support. Rounding is paid only on the actual small shift
of the ordinary character tuple. -/
noncomputable section
namespace Cyclic.Orders.Flag.Assembly
open NearFour NearFour.Exact
open NearFour.Exact.Cubic (Turns)
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p m d k n N R M a b : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {U : Fin k → ZMod p} {Z : ZMod p → Vec m} {y ξ : ZMod p} {W : ℝ}

lemma centered_bound (h : Bohr γ (eps N) y) : ‖centered γ y‖ ≤ eps N :=
  (pi_norm_le_iff_of_nonneg (eps_pos _).le).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact h i

lemma centered_char (γ : Fin m → ZMod p) (y : ZMod p) :
    Congruent γ y (centered γ y) := fun _ => center_congruent _

lemma measured (V : Vec m →ₗ[ℝ] ℝ) (h : Tracks γ χ (2^a) V ξ) (ha : a+8 ≤ N)
    (hγ : Bohr γ (eps N) y) (hχ : Bohr χ (eps N) y) :
    Turns (1/200) ((ξ.val:ℝ)*y.val/p - V (centered γ y)) := by
  obtain ⟨z,hz⟩ := h y _ _ (centered_char γ y) (centered_char χ y)
  have hv := (max_le (centered_bound hγ) (centered_bound hχ)).trans (eps_le ha)
  exact ⟨z,hz.trans ((mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (2:ℝ)^a)).trans
    (eps_scaled _))⟩

variable [NeZero p]

lemma round_small (L : Vec k →ₗ[ℝ] ℝ) (hk : k ≤ n)
    (hsmall : ‖centered U y‖ ≤ 2^n * eps N) (hN : n+n+8 ≤ N) :
    Turns (1/200) (((rounded U L).val:ℝ)*y.val/p - L (centered U y)) := by
  have hsize : k ≤ 2^n := hk.trans Nat.lt_two_pow_self.le
  obtain ⟨z,hz⟩ := Test.rounded (γ := U) (χ := U) L hsize y _ _
    (centered_char U y) (centered_char U y)
  rw [max_self] at hz
  refine ⟨z,hz.trans ((mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (2:ℝ)^n)).trans ?_)⟩
  rw [← mul_assoc,← pow_add]
  exact (mul_le_mul_of_nonneg_left (eps_le hN) (by positivity : 0 ≤ (2:ℝ)^(n+n))).trans
    (eps_scaled _)

lemma difference {u v : ℝ} {Γ : ZMod p}
    (ha : Turns (1/200) ((ξ.val:ℝ)*y.val/p - u))
    (hb : Turns (1/200) (u-v))
    (hc : Turns (1/200) ((Γ.val:ℝ)*y.val/p - v)) :
    Turns (1/50) (((ξ-Γ).val:ℝ)*y.val/p) := by
  obtain ⟨z,hz⟩ := (ha.add hb).sub hc
  obtain ⟨b,he⟩ := Test.turn_add (ξ-Γ) Γ y
  rw [sub_add_cancel] at he
  refine ⟨z-b,?_⟩
  rw [Int.cast_sub,← he]
  refine le_trans (le_of_eq (congrArg abs ?_)) (hz.trans (by norm_num))
  ring

theorem rounded_in_box (P : Projected n M γ χ Z W) (V : Vec m →ₗ[ℝ] ℝ)
    (L : Vec P.k →ₗ[ℝ] ℝ) (ht : Tracks γ χ (2^a) V ξ) (ha : a+8 ≤ N)
    (hN : n+n+8 ≤ N) {B : Fin b → ZMod p} {w : ZMod p → ℝ}
    (hw : Kernel B R k w) (hR : 5 ≤ R)
    (hclose : ∀ y, Bohr B (eps R) y → Bohr γ (eps N) y ∧ Bohr χ (eps N) y ∧
      Turns (1/200) (V (centered γ y) - L (centered P.freq y))) :
    InBox B k (ξ-rounded P.freq L) := by
  refine support_of_close hw hR _ ?_
  intro y hy
  obtain ⟨hγ,hχ,hstep⟩ := hclose y hy
  have hle := eps_le (show n ≤ N by omega)
  obtain ⟨_,_,hc⟩ := P.shift y (hγ.mono hle) (hχ.mono hle)
  have hu := hc.trans (mul_le_mul_of_nonneg_left
    (max_le (centered_bound hγ) (centered_bound hχ)) (by positivity))
  exact difference (measured V ht ha hγ hχ) hstep (round_small L P.lifts.size hu hN)

#print axioms round_small
#print axioms rounded_in_box
end Cyclic.Orders.Flag.Assembly
end
