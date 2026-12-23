import OrdersControlNearFourShear
import OrdersControlNearFourParallel
import OrdersCoordExpRat
import ControlPeriodChar

/-! Realize characters using one horizontal coordinate and the same
clock as the sampled blocks. The bound is absolute, including at
composite moduli. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Clock
open Gowers
open Control.Period (phase_norm phase_step)
variable {d p : ℕ} [NeZero p] (G : Model d)

theorem phase_on_axis (i : Fin d) (hi : G.w i = 1) :
    G.Decoder 1 8 (fun x => Gowers.e (x i)) := by
  refine G.decoder_of_steps (by norm_num) (fun _ => (phase_norm _).le) ?_ ?_
  · intro x z hz
    obtain ⟨n,hn⟩ := hz i
    change Gowers.e (G.mul x z i) = Gowers.e (x i)
    rw [G.mul_low (G.level_one x) (G.level_one z) i (by omega),hn,Gowers.e,Gowers.e,
      Complex.ofReal_add,Complex.ofReal_intCast,mul_add,Complex.exp_add,
      mul_comm _ (n:ℂ),Complex.exp_int_mul_two_pi_mul_I,mul_one]
  intro b x
  rw [G.mul_low (G.level_one b) (G.level_one x) i (by omega)]
  have he : Gowers.e (b i + x i) = Gowers.e (b i) * Gowers.e (x i) := by
    rw [Gowers.e,Gowers.e,Gowers.e,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [he,← sub_one_mul,norm_mul,phase_norm,mul_one]
  exact (phase_step _).trans (by
    rw [show (2:ℝ)^3 = 8 by norm_num]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by norm_num))

theorem horizontal (i : Fin d) (hi : G.w i = 1) (ξ : ZMod p) :
    ∃ u : ZMod p → Vec d, G.Polynomial u ∧
      ∀ x y, ‖chi ξ x - chi ξ y‖ ≤ 8 * G.dist (u x) (u y) := by
  let v := axis i ((ξ.val:ℝ)/p)
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hl : G.Linear p v := by
    rw [Model.Linear,G.pow_axis]
    have he : (p:ℝ) • v = axis i (ξ.val:ℝ) := by
      ext j
      by_cases h : j = i
      · rw [h,Pi.smul_apply,smul_eq_mul,show v i = _ from axis_self _ _,mul_div_cancel₀ _ hp,
          axis_self]
      simp [v,axis,h]
    rw [he]
    simpa using axis_int i (ξ.val:ℤ)
  have he (x : ZMod p) : chi ξ x = Gowers.e (G.orbit v x i) := by
    rw [chi_val,Model.orbit,G.pow_axis,Pi.smul_apply,smul_eq_mul,axis_self,← mul_div_assoc,
      mul_comm (x.val:ℝ)]
  exact ⟨_,hl.polynomial,fun x y => by rw [he x,he y];exact (phase_on_axis G i hi).2 _ _⟩

theorem character_factor (ξ : ZMod p) :
    ∃ u : ZMod p → Vec ((shear 1 0).dim 1), ((shear 1 0).model 1).Polynomial u ∧
      ∀ x y, ‖chi ξ x - chi ξ y‖ ≤ 8 * ((shear 1 0).model 1).dist (u x) (u y) := by
  have h : (shear 1 0).edge (.x 0) .base := trivial
  refine horizontal _ ((shear 1 0).key 1 0 _ _ h) ?_ ξ
  exact ((shear 1 0).weight_key 1 0 h).trans rfl

end Clock

theorem block_character :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p : ℕ} [NeZero p] (ξ : ZMod p), Block C C (Gowers.chi ξ) := by
  obtain ⟨C,_,h⟩ := shear_pull_uniform
  obtain ⟨D,hD,J,hs,hr,hp,hu⟩ := h (R := 1) (r := 1) (s := 0) (m := 1)
    (B := 8) le_rfl (by decide) le_rfl (by norm_num) (by norm_num)
  let n := 720+(3*C+1)
  have hn : (2:ℝ)*8^C ≤ 2^n := by
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  refine ⟨n,by unfold n;omega,?_⟩
  intro p _ ξ
  obtain ⟨u,hpoly,hg⟩ := Clock.character_factor ξ
  intro N _ t q
  refine Clock.assemble (ι := Unit) (d := fun _ => (shear 1 0).dim 1) (e := fun _ => D)
    (p := p) (N := N) (D := n) (fun _ => (shear 1 0).model 1) (fun _ => J)
    (fun _ => u) (fun _ => hpoly) (by norm_num : (0:ℝ) ≤ 8) (by positivity) hn
    ?_ (fun _ => hs) (fun _ => hr) (fun _ => hp) (fun _ => hu) (Gowers.chi ξ) ?_ ?_ t q
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_smul]
    unfold n
    omega
  · intro x
    rw [Gowers.chi_val]
    exact (Control.Period.phase_norm _).le
  intro x y δ _ hd
  exact (hg x y).trans (mul_le_mul_of_nonneg_left (hd ()) (by norm_num))

#print axioms block_character
end Cyclic.Orders.NearFour
end
