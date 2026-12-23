import OrdersPinPosterior

/-! The posterior may have arbitrary nonnegative weights, including
zeros. All pair sums use the same two weights. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

variable {I X : Type} [Fintype I] [Fintype X]

def mix (u : I → ℝ) (f : I → ℂ) := ∑ i, (u i:ℂ) * f i

def pair (u : I → ℝ) (f : I → I → ℝ) := ∑ i, ∑ j, u i * u j * f i j

lemma mix_sq (u : I → ℝ) (f : I → ℂ) :
    ‖mix u f‖ ^ 2 = pair u (fun i j => (f i * conj (f j)).re) := by
  rw [← Complex.normSq_eq_norm_sq]
  have he := congrArg Complex.re (Complex.mul_conj (mix u f))
  rw [Complex.ofReal_re] at he
  rw [← he]
  simp only [mix,pair,map_sum,map_mul,Complex.conj_ofReal,sum_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul]

lemma pair_mono {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) {f g : I → I → ℝ}
    (h : ∀ i j, 0 < u i → 0 < u j → f i j ≤ g i j) :
    pair u f ≤ pair u g := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rcases (hu i).eq_or_lt with e|hi
  · simp [← e]
  rcases (hu j).eq_or_lt with e|hj
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h i j hi hj) (mul_pos hi hj).le

lemma pair_add (u : I → ℝ) (f g : I → I → ℝ) :
    pair u (fun i j => f i j + g i j) = pair u f + pair u g := by
  simp only [pair,mul_add,sum_add_distrib]

lemma pair_scale (u : I → ℝ) (c : ℝ) (f : I → I → ℝ) :
    pair u (fun i j => c * f i j) = c * pair u f := by
  simp only [pair,mul_sum,mul_left_comm c]

lemma pair_const (u : I → ℝ) (c : ℝ) :
    pair u (fun _ _ => c) = (∑ i, u i)^2 * c := by
  simp only [pair,sq,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

lemma pair_sum (u : I → ℝ) (f : X → I → I → ℝ) :
    (∑ x, pair u (f x)) = pair u (fun i j => ∑ x, f x i j) := by
  simp only [pair,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma orientation (z : ℂ) : ∃ w : ℂ, ‖w‖ = 1 ∧ (w * z).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  have h' := norm_ne_zero_iff.mpr h
  refine ⟨conj z / (‖z‖:ℂ),by simp [h'],?_⟩
  rw [div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (by exact_mod_cast h'),Complex.ofReal_re]

theorem common_lower {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (V : X → ℂ)
    (hV : Gowers.Bdd V) (F : I → X → ℂ) {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ i, 0 < u i → L ≤ ‖∑ x, V x * F i x‖) :
    ∃ w : I → ℂ, (∀ i, ‖w i‖ = 1) ∧
      ((∑ i, u i)*L)^2 ≤ (Fintype.card X:ℝ) *
        ∑ x, ‖mix u (fun i => w i * F i x)‖^2 := by
  choose w hw he using fun i => orientation (∑ x, V x * F i x)
  let m := fun x => mix u (fun i => w i * F i x)
  have eq : (∑ x, V x * m x) = ∑ i, (u i:ℂ) * (w i * ∑ x, V x * F i x) := by
    simp only [m,mix,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h₁ : (∑ i, u i)*L ≤ (∑ x, V x * m x).re := by
    rw [eq,Complex.re_sum,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [Complex.re_ofReal_mul,he]
    rcases (hu i).eq_or_lt with e|hi
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (h i hi) hi.le
  have h₂ : (∑ i, u i)*L ≤ ∑ x, ‖m x‖ :=
    h₁.trans ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (sum_le_sum fun x _ => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hV _))))
  refine ⟨w,hw,(pow_le_pow_left₀ (mul_nonneg (sum_nonneg fun i _ => hu i) hl) h₂ 2).trans ?_⟩
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun x => ‖m x‖)

#print axioms common_lower
end Cyclic.Orders.Joint.Pin
end
