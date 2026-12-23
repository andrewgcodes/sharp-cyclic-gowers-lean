import GowersFourier

/-! A weighted finite Gram comparison. One Cauchy step in the
base point suffices if the reflected Gram has the opposite twist. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.GramPair
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {T X : Type} [Fintype T] [Fintype X]

def pair (a b : X → ℂ) : ℂ := 𝔼 x, a x * conj (b x)

def avg (w : T → ℝ) (c : T → ℂ) (U : T → X → ℂ) (x : X) : ℂ :=
  𝔼 t, (w t:ℂ) * c t * U t x

def test (w : T → ℝ) (c d : T → ℂ) (K : T → T → ℂ) : ℂ :=
  𝔼 t, 𝔼 v, (w t:ℂ) * (w v:ℂ) * c t * d v * K t v

lemma mul_bdd {z y : ℂ} (hz : ‖z‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖z*y‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ hz (norm_nonneg _) hy

lemma pair_bdd [Nonempty X] {a b : X → ℂ} (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ x, ‖b x‖ ≤ 1) :
    ‖pair a b‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun x _ => ?_)
  exact mul_bdd (ha x) (by rw [Complex.norm_conj]; exact hb x)

lemma gram_eq (w : T → ℝ) (c : T → ℂ) (U : T → X → ℂ) :
    test w c (fun v => conj (c v)) (fun t v => pair (U t) (U v)) =
      ↑(𝔼 x, ‖avg w c U x‖ ^ 2) := by
  rw [Complex.ofReal_expect]
  simp only [avg,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,conj_expect,
    Fintype.expect_mul_expect,map_mul,Complex.conj_ofReal]
  conv_rhs => rw [expect_comm]
  unfold test
  refine expect_congr rfl fun t _ => ?_
  rw [expect_comm (f := fun x v =>
    (w t:ℂ) * c t * U t x * (↑(w v) * conj (c v) * conj (U v x)))]
  refine expect_congr rfl fun v _ => ?_
  dsimp only
  rw [pair,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  ring

lemma amplify [Nonempty X] {w : T → ℝ} {c : T → ℂ} {U : T → X → ℂ}
    {g : X → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) {κ : ℝ} (hk : 0 ≤ κ)
    (h : κ ≤ (pair (avg w c U) g).re) :
    κ^2 ≤ ‖test w c (fun v => conj (c v)) (fun t v => pair (U t) (U v))‖ := by
  have h₂ : (𝔼 x, ‖g x‖ ^ 2) ≤ 1 := expect_le univ_nonempty fun x _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (hg x) 2).trans_eq (one_pow _)
  have hn : 0 ≤ 𝔼 x, ‖avg w c U x‖ ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  rw [gram_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  exact (pow_le_pow_left₀ hk (h.trans (Complex.re_le_norm _)) 2).trans
    ((complex_CS _ _).trans (mul_le_of_le_one_right hn h₂))

lemma freeze [Nonempty X] (w : T → ℝ) {c : T → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1)
    {V : T → X → ℂ} (hV : ∀ t x, ‖V t x‖ ≤ 1) (K : T → T → ℂ) :
    ∃ a b : T → ℂ, (∀ t, ‖a t‖ ≤ 1) ∧ (∀ v, ‖b v‖ ≤ 1) ∧
      ‖test w c (fun v => conj (c v)) (fun t v => K t v * pair (V v) (V t))‖ ≤
        ‖test w a b K‖ := by
  let a (x : X) (t : T) := c t * conj (V t x)
  let b (x : X) (v : T) := conj (c v) * V v x
  have he : test w c (fun v => conj (c v)) (fun t v => K t v * pair (V v) (V t)) =
      𝔼 x, test w (a x) (b x) K := by
    unfold test
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun t _ => ?_
    conv_rhs => rw [expect_comm]
    refine expect_congr rfl fun v _ => ?_
    dsimp only
    rw [pair,mul_expect,mul_expect]
    refine expect_congr rfl fun x _ => ?_
    unfold a b
    ring
  rw [he]
  obtain ⟨x,_,hx⟩ := exists_le_of_le_expect univ_nonempty
    (RCLike.norm_expect_le (K := ℂ) (f := fun x => test w (a x) (b x) K))
  exact ⟨a x,b x,fun t => mul_bdd (hc t) (by rw [Complex.norm_conj]; exact hV t x),
    fun v => mul_bdd (by rw [Complex.norm_conj]; exact hc v) (hV v x),hx⟩


lemma compare {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) (hm : (𝔼 t, w t) = 1)
    {c d : T → ℂ} (hc : ∀ t, ‖c t‖ ≤ 1) (hd : ∀ v, ‖d v‖ ≤ 1)
    {P : T → Prop} {δ η : ℝ} (hδ : 0 ≤ δ)
    (hp : (𝔼 t, if P t then 0 else w t) ≤ η)
    {K J : T → T → ℂ} (hK : ∀ t v, ‖K t v‖ ≤ 1) (hJ : ∀ t v, ‖J t v‖ ≤ 1)
    (he : ∀ t v, P t → P v → ‖K t v - J t v‖ ≤ δ) :
    ‖test w c d K‖ - ‖test w c d J‖ ≤ δ + 4*η := by
  let D (t : T) := if P t then (0:ℝ) else w t
  have hD (t : T) : 0 ≤ D t := by unfold D; split <;> first | exact hw t | exact le_rfl
  have hp' : (𝔼 t, D t) ≤ η := hp
  have point (t v : T) : w t * w v * ‖K t v - J t v‖ ≤
      w t * w v * δ + 2 * (D t * w v) + 2 * (w t * D v) := by
    have h₀ := mul_nonneg (hw t) (hw v)
    have h₁ := mul_nonneg h₀ hδ
    have h₂ := mul_le_mul_of_nonneg_left
      ((norm_sub_le (K t v) (J t v)).trans (add_le_add (hK t v) (hJ t v))) h₀
    by_cases ht : P t
    · by_cases hv : P v
      · simpa only [D,ht,hv,if_true,mul_zero,zero_mul,add_zero] using
          mul_le_mul_of_nonneg_left (he t v ht hv) h₀
      · rw [show D v = w v from if_neg hv]
        linarith [mul_nonneg (hD t) (hw v)]
    · rw [show D t = w t from if_neg ht]
      linarith [mul_nonneg (hw t) (hD v)]
  apply (norm_sub_norm_le _ _).trans
  unfold test
  rw [← expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  calc
    _ ≤ 𝔼 t, 𝔼 v, (w t * w v * δ + 2 * (D t * w v) + 2 * (w t * D v)) := by
      refine expect_le_expect fun t _ => ?_
      rw [← expect_sub_distrib]
      apply (RCLike.norm_expect_le (K := ℂ)).trans
      refine expect_le_expect fun v _ => ?_
      rw [← mul_sub, mul_assoc ((w t:ℂ) * (w v:ℂ)), norm_mul, norm_mul, norm_mul,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (hw t),abs_of_nonneg (hw v)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (mul_nonneg (hw t) (hw v)) (mul_bdd (hc t) (hd v)))
        (norm_nonneg _)).trans (point t v)
    _ ≤ _ := by
      simp only [expect_add_distrib,← mul_expect,← expect_mul,hm,mul_one,one_mul]
      linarith
end Cyclic.Orders.NearFour.Exact.GramPair
end
