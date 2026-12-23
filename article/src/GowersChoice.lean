import GowersAxis

/-! Selection against a prescribed real test in any coordinate. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

open scoped Classical

def coeff (V : ZMod p → ℝ) (b : ZMod p) := 𝔼 t, V t * cosine b t

theorem cosine_bound (b y : ZMod p) : |cosine b y| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_chi b y).le

theorem coeff_eq (V : ZMod p → ℝ) (b : ZMod p) :
    coeff V b = (hat (fun t => ↑(V t)) b).re := by
  simp only [coeff, cosine, hat, Complex.re_expect, Complex.re_ofReal_mul, Complex.conj_re]

theorem coeff_energy {V : ZMod p → ℝ} (hV : unit V) : (∑ b, coeff V b ^ 2) ≤ 1 := by
  apply le_trans _ (spectrum_le_one hV)
  refine sum_le_sum fun b _ => ?_
  rw [coeff_eq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

theorem mass_nn (f : ZMod p → ℝ) (a : X p d) (b : ZMod p) :
    0 ≤ freqMass f a b := spectrum_nonneg _ _

theorem mass_le {f : ZMod p → ℝ} (hf : unit f) (a : X p d) (b : ZMod p) :
    freqMass f a b ≤ 1 :=
  (single_le_sum (s := univ) (fun j _ => mass_nn f a j) (mem_univ b)).trans (freqMass_bound hf a)

theorem S_expansion (i : Fin (d+1)) (f : ZMod p → ℝ) (a : X p d) (t : ZMod p) :
    S f (axis i a t) = ∑ b, freqMass f a b * cosine b t := by
  have h := congrArg Complex.re ((autocorrR_cast (faceFn f a) t).trans
    (autocorr_expansion _ _))
  rw [S_axis]
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul, cosine, freqMass,
    spectrum] using h

theorem spectrum_ip (i : Fin (d+1)) (f : ZMod p → ℝ) (a : X p d) (V : ZMod p → ℝ) :
    ip (S f ∘ axis i a) V = ∑ b, freqMass f a b * coeff V b := by
  simp only [ip, Function.comp_def, S_expansion i, sum_mul, expect_sum_comm, coeff, mul_expect]
  exact sum_congr rfl fun b _ => expect_congr rfl fun t _ => by ring

theorem S_unit {f : ZMod p → ℝ} (hf : unit f) : unit (S (d := k) f) := S_bound hf

theorem ip_le_one [Fintype α] [Nonempty α] {F G : α → ℝ} (hf : unit F) (hg : unit G) :
    ip F G ≤ 1 := by
  apply expect_le univ_nonempty
  intro x _
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_one₀ (hf x) (abs_nonneg _) (hg x)

theorem no_frequency {f : ZMod p → ℝ} (hf : unit f) (a : X p d) {V : ZMod p → ℝ}
    (hV : unit V) {η : ℝ} (hη : 0 < η)
    (h : ¬ ∃ b, η^2/16 ≤ freqMass f a b ∧ η/2 ≤ coeff V b) :
    (∑ b, freqMass f a b * coeff V b) ≤ η * 3/4 := by
  have he (b : ZMod p) :
      freqMass f a b * coeff V b ≤ η/2 * freqMass f a b + η/4 * coeff V b ^ 2 := by
    by_cases hc : coeff V b ≤ η/2
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hc (mass_nn _ _ _)
    · have hb : freqMass f a b < η^2/16 :=
        not_le.mp fun hm => h ⟨b,hm,(not_le.mp hc).le⟩
      have h1 : η^2/16 ≤ η/4 * coeff V b := by nlinarith [not_le.mp hc]
      apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (mass_nn _ _ _))
      have h2 := mul_le_mul_of_nonneg_right (hb.le.trans h1)
        (show 0 ≤ coeff V b by linarith)
      nlinarith only [h2]
  apply le_trans (sum_le_sum (s := univ) (fun b _ => he b))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := mul_le_of_le_one_right (show 0 ≤ η/2 by positivity) (freqMass_bound hf a)
  have h2 := mul_le_of_le_one_right (show 0 ≤ η/4 by positivity) (coeff_energy hV)
  linarith

theorem choose_graph (i : Fin (d+1)) {f : ZMod p → ℝ} (hf : unit f)
    {V : X p (d+1) → ℝ} (hV : unit V) {η : ℝ} (hη : 0 < η)
    (h : η ≤ ip (S f) V) :
    ∃ (A : X p d → Prop) (ξ : X p d → ZMod p), η/4 ≤ Cube.pr A ∧
      ∀ a, A a → η^2/16 ≤ freqMass f a (ξ a) ∧ η/2 ≤ coeff (V ∘ axis i a) (ξ a) := by
  let P := fun a b => η^2/16 ≤ freqMass f a b ∧ η/2 ≤ coeff (V ∘ axis i a) b
  let A := fun a => ∃ b, P a b
  have he (a : X p d) :
      ip (S f ∘ axis i a) (V ∘ axis i a) ≤ (@ite ℝ (A a) (Classical.propDecidable _) 1 0) + η * 3/4 := by
    by_cases ha : A a
    · rw [if_pos ha]
      exact le_add_of_le_of_nonneg (ip_le_one (fun _ => S_bound hf _) (fun _ => hV _))
        (by positivity)
    · rw [if_neg ha, zero_add, spectrum_ip]
      exact no_frequency hf a (fun _ => hV _) hη ha
  have hl := (h.trans_eq (ip_axis i _ _)).trans (expect_le_expect (fun a _ => he a))
  rw [expect_add_distrib, Fintype.expect_const, ← pr_expect A] at hl
  have hA : η/4 ≤ Cube.pr A := by linarith
  let ξ := fun a => if h : A a then Classical.choose h else 0
  refine ⟨A,ξ,hA,fun a ha => ?_⟩
  unfold ξ
  rw [dif_pos ha]
  exact Classical.choose_spec ha

def selected (i : Fin (d+1)) (f : ZMod p → ℝ) (U : X p d → Prop)
    (ξ : X p d → ZMod p) (x : X p (d+1)) : ℝ :=
  let a := eraseAxis i x
  if U a then freqMass f a (ξ a) * cosine (ξ a) (x i) else 0

theorem selected_axis (i : Fin (d+1)) (f : ZMod p → ℝ) (U : X p d → Prop)
    (ξ : X p d → ZMod p) (a : X p d) (t : ZMod p) :
    selected i f U ξ (axis i a t) =
      if U a then freqMass f a (ξ a) * cosine (ξ a) t else 0 := by
  simp only [selected, erase_axis, axis_same]

theorem selected_unit (i : Fin (d+1)) {f : ZMod p → ℝ} (hf : unit f) (U : X p d → Prop)
    (ξ : X p d → ZMod p) : unit (selected i f U ξ) := by
  intro x
  unfold selected
  dsimp only
  split
  · rw [abs_mul, abs_of_nonneg (mass_nn _ _ _)]
    exact mul_le_one₀ (mass_le hf _ _) (abs_nonneg _) (cosine_bound _ _)
  · simp

theorem selected_ip (i : Fin (d+1)) (f : ZMod p → ℝ) (U : X p d → Prop)
    (ξ : X p d → ZMod p) (V : X p (d+1) → ℝ) :
    ip (selected i f U ξ) V =
      𝔼 a, if U a then freqMass f a (ξ a) * coeff (V ∘ axis i a) (ξ a) else 0 := by
  rw [ip_axis i]
  refine expect_congr rfl fun a _ => ?_
  by_cases h : U a
  · simp only [ip, Function.comp_def, selected_axis, h, if_true, coeff, mul_expect]
    exact expect_congr rfl fun t _ => by ring
  · simp [ip,selected_axis,h]

#print axioms choose_graph
#print axioms selected_ip
end Cyclic.Gowers.Glue
