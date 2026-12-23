import OrdersGowersFlagScore
import OrdersGowersFlagFourth
import OrdersFibreExactFourCenter

/-! Translate the local measured graph into an all-shift estimate.
For a displacement outside the local region the allowed error is at
least one, so rounding the residual suffices. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open NearFour (Vec)
open NearFour.Exact (Congruent Bohr Tracks center center_unique)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r m d n : ℕ} [NeZero p]
  {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}

namespace Weights

lemma ident {x : ZMod p} {v : Vec m} (hv : Congruent γ x v)
    (hn : 2 ≤ n) (h : ‖v‖ ≤ eps n) : centered γ x = v ∧ Bohr γ (eps n) x := by
  have hb (i) : |v i| ≤ eps n := (norm_le_pi_norm v i).trans h
  have he : centered γ x = v := by
    funext i
    apply center_unique
    · obtain ⟨z,hz⟩ := hv i
      rw [ZMod.toAddCircle_apply,sub_eq_iff_eq_add'.mp hz,AddCircle.coe_add]
      symm
      rw [add_eq_left,AddCircle.coe_eq_zero_iff]
      exact ⟨z,by simp⟩
    exact (hb i).trans_lt ((eps_le hn).trans_lt (by norm_num [eps]))
  exact ⟨he,fun i => by rw [← he] at hb; exact hb i⟩

theorem all_shifts (hn : 2 ≤ n) {V : Vec m → ℝ} {ξ : ZMod p}
    (h : ∀ y, Bohr γ (eps n) y → Bohr χ (eps n) y →
      ∃ i : ℤ, |(ξ.val:ℝ)*y.val/p - V (centered γ y) - i| ≤
        2^n * max ‖centered γ y‖ ‖centered χ y‖) :
    Tracks γ χ (2^n) V ξ := by
  intro y l v hl hv
  by_cases hsm : max ‖l‖ ‖v‖ ≤ eps n
  · obtain ⟨el,hγ⟩ := ident hl hn (le_trans (le_max_left ..) hsm)
    obtain ⟨ev,hχ⟩ := ident hv hn (le_trans (le_max_right ..) hsm)
    simpa only [el,ev] using h y hγ hχ
  have hb := (div_le_iff₀' (by positivity : (0:ℝ) < 2^n)).mp (le_of_not_ge hsm)
  exact ⟨_,(abs_sub_round _).trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans hb)⟩

lemma single_le {g : ZMod p → ℂ} {P : ZMod p → Prop} {ξ : ZMod p} (h : P ξ) :
    ‖hat g ξ‖^4 ≤ amount g P := by
  unfold amount
  refine le_trans ?_ (single_le_sum (f := fun a => if P a then ‖hat g a‖^4 else 0)
    (fun i _ => by split <;> positivity) (mem_univ ξ))
  rw [if_pos h]

theorem choose {g : ZMod p → ℂ} (hg : Bdd g) {P : ZMod p → Prop}
    (hn : 1 ≤ n) (h : eps n ≤ amount g P) : ∃ ξ, P ξ ∧ eps n ≤ ‖hat g ξ‖ := by
  by_contra! hh
  have hm : amount g P ≤ ∑ ξ, ‖hat g ξ‖^2 * (eps n)^2 := by
    refine sum_le_sum fun ξ _ => ?_
    split
    next hv =>
      rw [show (4:ℕ) = 2+2 from rfl,pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hh ξ hv).le 2) (sq_nonneg _)
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← sum_mul] at hm
  have he := h.trans (hm.trans (mul_le_of_le_one_left (sq_nonneg _) (spectrum_mass hg)))
  have hu := (eps_le hn).trans_lt (by norm_num [eps] : eps 1 < 1)
  nlinarith [eps_pos n]

end Weights

theorem Graph.strong {f : ZMod p → ℂ} {Z : ZMod p → Vec m} {T : Tensor r m}
    {b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ} {E : X p r → Prop} {ξ : X p r → ZMod p}
    (h : Graph n f γ χ Z T b E ξ) (hn : 2 ≤ n) :
    Weights.Strong (n*4) (der f) γ χ (fun x => T (Z ∘ x) + ∑ i, b i x) := by
  have hle : n ≤ n*4 := by omega
  refine (eps_le hle).trans (h.popular.trans (Cube.pr_mono ?_))
  intro x hx
  unfold Weights.good
  rw [eps_pow]
  refine (pow_le_pow_left₀ (eps_pos _).le (h.heavy _ hx) 4).trans ?_
  let V : X p r → Vec m →ₗ[ℝ] ℝ := fun y => T (Z ∘ y) + ∑ i, b i y
  have hT : Tracks γ χ (2^n) (V x) (ξ x) :=
    Weights.all_shifts (V := V x) hn (h.tracks x hx)
  exact (Weights.single_le (g := der f x) hT).trans
    (Weights.track_mono (V := V) (g := der f) (γ := γ) (χ := χ) x hle)

#print axioms Graph.strong
#print axioms Weights.choose
end Cyclic.Orders.Flag
end
