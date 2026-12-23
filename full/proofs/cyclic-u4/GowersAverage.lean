import GowersGlueDefs

/-! Weighted averaging with a regularized denominator. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

variable [Fintype β]

section
variable [Fintype α]

def ip (F G : α → ℝ) := 𝔼 x, F x * G x
def energy (F : α → ℝ) := 𝔼 x, F x ^ 2
def err (F G : α → ℝ) := energy (fun x => F x - G x)

theorem ip_self (F : α → ℝ) : ip F F = energy F := by simp only [ip,energy,sq]

theorem ip_comm (F G : α → ℝ) : ip F G = ip G F := by simp only [ip, mul_comm]

theorem ip_sub (F G U : α → ℝ) : ip F (fun x => G x - U x) = ip F G - ip F U := by
  simp only [ip, mul_sub, expect_sub_distrib]

theorem energy_nonneg (F : α → ℝ) : 0 ≤ energy F :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem unit.energy_le [Nonempty α] {F : α → ℝ} (hf : unit F) : energy F ≤ 1 := by
  refine expect_le univ_nonempty fun x _ => ?_
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2

theorem ip_sq [Nonempty α] {F : α → ℝ} (hf : unit F) (G : α → ℝ) :
    ip F G ^ 2 ≤ energy G := by
  apply le_trans (expect_mul_sq_le_sq_mul_sq univ F G)
  exact mul_le_of_le_one_left (energy_nonneg _) hf.energy_le

theorem ip_error [Nonempty α] {F G U : α → ℝ} (hf : unit F) (he : err G U ≤ γ^2)
    (hγ : 0 ≤ γ) : ip F G - γ ≤ ip F U := by
  have h := (ip_sq hf _).trans he
  rw [ip_sub] at h
  linarith [le_of_sq_le_sq h hγ]

theorem ip_energy (F G : α → ℝ) : 2 * ip F G ≤ energy F + energy G := by
  unfold ip energy
  rw [mul_expect, ← expect_add_distrib]
  exact expect_le_expect fun x _ => by nlinarith [sq_nonneg (F x - G x)]

end

theorem ratio_bound {a b : ℝ} (ha : |a| ≤ b) (hτ : 0 < τ) :
    |a/(τ+b)| ≤ 1 := by
  have hb := (abs_nonneg a).trans ha
  rw [abs_div, abs_of_pos (by linarith : 0 < τ+b), div_le_iff₀ (by linarith)]
  linarith

theorem ratio_error {a b a' b' : ℝ} (ha : |a| ≤ b) (hb' : 0 ≤ b') (hτ : 0 < τ) :
    |a'/(τ+b') - a/(τ+b)| ≤ (|a'-a| + |b'-b|)/τ := by
  have hb := (abs_nonneg a).trans ha
  have h : a'/(τ+b') - a/(τ+b) = ((a'-a) - (b'-b)*(a/(τ+b))) / (τ+b') := by
    field_simp
    ring
  rw [h, abs_div, abs_of_pos (show 0 < τ + b' by positivity)]
  apply div_le_div₀ (by positivity) _ hτ (le_add_of_nonneg_right hb')
  apply le_trans (abs_sub _ _)
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (ratio_bound ha hτ))

namespace Weights

variable (W : Weights α)

theorem le_one (x : α) (j : Fin W.J) : W.w x j ≤ 1 :=
  (single_le_sum (s := univ) (fun i _ => W.nonneg x i) (mem_univ j)).trans_eq (W.total x)

def mass (s : β → α) (j : Fin W.J) := 𝔼 t, W.w (s t) j

def moment (s : β → α) (f : β → ℝ) (j : Fin W.J) := 𝔼 t, W.w (s t) j * f t

def avg (τ : ℝ) (x : α) (s : β → α) (f : β → ℝ) :=
  ∑ j, W.w x j * (W.moment s f j / (τ + W.mass s j))

def loss (τ : ℝ) (x : α) (s : β → α) :=
  ∑ j, W.w x j * (τ / (τ + W.mass s j))

theorem mass_nn (s : β → α) (j : Fin W.J) : 0 ≤ W.mass s j :=
  expect_nonneg fun _ _ => W.nonneg _ _

theorem moment_abs (s : β → α) {f : β → ℝ} (hf : unit f) (j : Fin W.J) :
    |W.moment s f j| ≤ W.mass s j := by
  apply le_trans (abs_expect_le _ _)
  refine expect_le_expect fun t _ => ?_
  rw [abs_mul, abs_of_nonneg (W.nonneg _ _)]
  exact mul_le_of_le_one_right (W.nonneg _ _) (hf t)

theorem combine {v : Fin W.J → ℝ} (x : α) {c : ℝ} (h : ∀ j, |v j| ≤ c) :
    |∑ j, W.w x j * v j| ≤ c := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ j, W.w x j * c := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (W.nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (h _) (W.nonneg _ _)
    _ = c := by rw [← sum_mul, W.total, one_mul]

theorem avg_unit (hτ : 0 < τ) (x : α) (s : β → α) {f : β → ℝ} (hf : unit f) :
    |W.avg τ x s f| ≤ 1 :=
  W.combine x (fun j => ratio_bound (W.moment_abs s hf j) hτ)

theorem loss_nn (hτ : 0 < τ) (x : α) (s : β → α) : 0 ≤ W.loss τ x s :=
  sum_nonneg fun j _ => mul_nonneg (W.nonneg _ _) (div_nonneg hτ.le (add_nonneg hτ.le (W.mass_nn s j)))

theorem loss_le (hτ : 0 < τ) (x : α) (s : β → α) : W.loss τ x s ≤ 1 := by
  apply le_trans _ (W.total x).le
  refine sum_le_sum fun j _ => mul_le_of_le_one_right (W.nonneg _ _) ?_
  have hb := W.mass_nn s j
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hb)

theorem loss_mean (hτ : 0 < τ) (s : β → α) :
    (𝔼 t, W.loss τ (s t) s) ≤ W.J * τ := by
  unfold loss
  rw [expect_sum_comm]
  apply le_trans (sum_le_card_nsmul _ _ τ ?_)
  · simp
  · intro j _
    rw [← expect_mul]
    change W.mass s j * _ ≤ _
    have hb := W.mass_nn s j
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

theorem avg_sub (x : α) (s : β → α) (f g : β → ℝ) :
    W.avg τ x s (fun t => f t - g t) = W.avg τ x s f - W.avg τ x s g := by
  simp only [avg, moment, mul_sub, expect_sub_distrib, sub_div, sum_sub_distrib]

theorem avg_nonneg (hτ : 0 < τ) (x : α) (s : β → α) {f : β → ℝ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ W.avg τ x s f :=
  sum_nonneg fun j _ => mul_nonneg (W.nonneg x j) (div_nonneg
    (expect_nonneg fun t _ => mul_nonneg (W.nonneg _ _) (hf t))
    (add_nonneg hτ.le (W.mass_nn _ _)))

theorem moment_ip (s : β → α) (f g : β → ℝ) :
    ip f (fun t => W.avg τ (s t) s g) =
      ∑ j, W.moment s f j * (W.moment s g j / (τ + W.mass s j)) := by
  unfold ip avg
  simp only [mul_sum, expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold moment
  rw [expect_mul]
  exact expect_congr rfl fun t _ => by ring

theorem self_adjoint (s : β → α) (f g : β → ℝ) :
    ip f (fun t => W.avg τ (s t) s g) = ip g (fun t => W.avg τ (s t) s f) := by
  rw [moment_ip, moment_ip]
  exact sum_congr rfl fun j _ => by ring

theorem positive (hτ : 0 < τ) (s : β → α) (f : β → ℝ) :
    energy (fun t => W.avg τ (s t) s f) ≤ ip f (fun t => W.avg τ (s t) s f) := by
  rw [moment_ip]
  let a := fun j => W.moment s f j / (τ + W.mass s j)
  calc
    _ ≤ 𝔼 t, ∑ j, W.w (s t) j * a j ^ 2 := by
      refine expect_le_expect fun t _ => ?_
      have he := (show Even (2:ℕ) by decide).convexOn_pow (𝕜 := ℝ)
      simpa only [smul_eq_mul] using! he.map_sum_le (t := univ) (w := W.w (s t)) (p := a)
        (fun j _ => W.nonneg _ j) (W.total _) (fun _ _ => Set.mem_univ _)
    _ ≤ _ := by
      rw [expect_sum_comm]
      refine sum_le_sum fun j _ => ?_
      rw [← expect_mul]
      change W.mass s j * a j ^ 2 ≤ W.moment s f j * a j
      apply le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hτ.le) (sq_nonneg _))
      have hb := W.mass_nn s j
      apply le_of_eq
      rw [sq, ← mul_assoc, show (τ + W.mass s j) * a j = W.moment s f j from
        mul_div_cancel₀ _ (by positivity)]

#print axioms positive
#print axioms self_adjoint


theorem contract (hτ : 0 < τ) (s : β → α) (f : β → ℝ) :
    energy (fun t => W.avg τ (s t) s f) ≤ energy f := by
  linarith [W.positive hτ s f, ip_energy f (fun t => W.avg τ (s t) s f)]

theorem avg_one (hτ : 0 < τ) (x : α) (s : β → α) :
    W.avg τ x s (fun _ => 1) = 1 - W.loss τ x s := by
  rw [eq_sub_iff_add_eq, avg, loss, ← sum_add_distrib]
  apply Eq.trans _ (W.total x)
  refine sum_congr rfl fun j _ => ?_
  have hb := W.mass_nn s j
  have hm : W.moment s (fun _ => 1) j = W.mass s j := by simp [moment,mass]
  rw [hm, ← mul_add, ← add_div, add_comm (W.mass s j), div_self (by positivity), mul_one]

theorem local_error (hτ : 0 < τ) (hε : 0 ≤ ε) (s : β → α) {f : β → ℝ} (hf : unit f)
    (hv : ∀ t u j, 0 < W.w (s t) j → 0 < W.w (s u) j → |f t - f u| ≤ ε) (t : β) :
    |f t - W.avg τ (s t) s f| ≤ ε + W.loss τ (s t) s := by
  have he (j : Fin W.J) (hj : 0 < W.w (s t) j) :
      |f t - W.moment s f j / (τ + W.mass s j)| ≤ ε + τ / (τ + W.mass s j) := by
    have hb := W.mass_nn s j
    have hc : |W.mass s j * f t - W.moment s f j| ≤ W.mass s j * ε := by
      rw [mass, moment, expect_mul, expect_mul, ← expect_sub_distrib]
      apply le_trans (abs_expect_le _ _)
      refine expect_le_expect fun u _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (W.nonneg _ _)]
      rcases (W.nonneg (s u) j).eq_or_lt with hu|hu
      · simp [← hu]
      · exact mul_le_mul_of_nonneg_left (hv t u j hj hu) hu.le
    have hpos : 0 < τ + W.mass s j := by positivity
    have hx := mul_le_mul_of_nonneg_left (hf t) hτ.le
    have hx' : |τ * f t| ≤ τ := by simpa [abs_mul, abs_of_pos hτ] using hx
    rw [← mul_div_cancel_right₀ (f t) hpos.ne', ← sub_div, abs_div, abs_of_pos hpos,
      div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    rw [show f t * (τ + W.mass s j) - W.moment s f j =
      τ * f t + (W.mass s j * f t - W.moment s f j) by ring]
    apply le_trans (abs_add_le _ _)
    nlinarith
  have hp : f t = ∑ j, W.w (s t) j * f t := by rw [← sum_mul, W.total, one_mul]
  have hq : ε = ∑ j, W.w (s t) j * ε := by rw [← sum_mul, W.total, one_mul]
  rw [hp, avg, ← sum_sub_distrib, hq, loss, ← sum_add_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub, ← mul_add, abs_mul, abs_of_nonneg (W.nonneg _ _)]
  rcases (W.nonneg (s t) j).eq_or_lt with hj|hj
  · simp [← hj]
  · exact mul_le_mul_of_nonneg_left (he j hj) hj.le

theorem smoothing [Nonempty β] (hτ : 0 < τ) (hγ : 0 ≤ γ) (hJ : W.J * τ ≤ γ^2/4)
    (s : β → α) {f : β → ℝ} (hf : unit f)
    (hv : ∀ t u j, 0 < W.w (s t) j → 0 < W.w (s u) j → |f t - f u| ≤ γ/2) :
    err f (fun t => W.avg τ (s t) s f) ≤ γ^2 := by
  calc
    _ ≤ 𝔼 t, (γ^2 / 2 + 2 * W.loss τ (s t) s) := by
      refine expect_le_expect fun t _ => ?_
      have hn := W.loss_nn hτ (s t) s
      have hb := W.loss_le hτ (s t) s
      have h := W.local_error hτ (show 0 ≤ γ/2 by positivity) s hf hv t
      have he := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at he
      nlinarith [sq_nonneg (γ/2 - W.loss τ (s t) s)]
    _ ≤ _ := by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      linarith [W.loss_mean hτ s]

#print axioms smoothing
end Weights
end Cyclic.Gowers.Glue
