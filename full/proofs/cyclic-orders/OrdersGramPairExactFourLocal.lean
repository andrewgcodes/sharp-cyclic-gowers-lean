import OrdersGramPairExactFourCore
import OrdersControlExactFourDefs
import OrdersGowersExactFourGoal
import OrdersPeel

/-! Compare two Gram matrices by the change of base point a ↦ a+t+v.
The diagonal phase is put entirely on the reflected family. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.GramPair
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p m r : ℕ}

abbrev Bil (m : ℕ) := Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ

def forward (γ : Fin m → ZMod p) (B : Bil m) (b : ZMod p → Vec m)
    (guard : ZMod p → ℂ) (g : ZMod p → ℝ) (t a : ZMod p) : ℂ :=
  guard a * e (-B (Test.vec γ t) (b a)) * g (a+t)

def reflected (γ : Fin m → ZMod p) (B : Bil m) (b : ZMod p → Vec m)
    (guard : ZMod p → ℂ) (g : ZMod p → ℝ) (t a : ZMod p) : ℂ :=
  guard a * e (B (Test.vec γ t) (b a) - B (Test.vec γ t) (Test.vec γ t)) * g (a-t)

def skew (γ : Fin m → ZMod p) (B : Bil m) (t v : ZMod p) : ℂ :=
  e (B (Test.vec γ t) (Test.vec γ v) - B (Test.vec γ v) (Test.vec γ t))

lemma exp_unit (x : ℝ) : ‖e x‖ = 1 := by
  simp [e,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

lemma exp_add (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma op_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (x : ℝ) {g : ℝ} (hg : |g| ≤ 1) :
    ‖z * e x * g‖ ≤ 1 :=
  mul_bdd (mul_bdd hz (exp_unit x).le) (by rwa [Complex.norm_real,Real.norm_eq_abs])

lemma product (z : ℂ) (x y g h : ℝ) :
    z * e x * g * conj (z * e y * h) =
      (↑(‖z‖^2) : ℂ) * (e (x-y) * g * h) := by
  rw [sub_eq_add_neg,exp_add,e_neg,map_mul,map_mul,Complex.conj_ofReal,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

lemma compare_phase {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {R : ℝ} (hd : ‖w-z‖ ≤ R) {x y : ℝ} (he : x = y ∨ ‖z‖ ≤ R)
    {g h : ℝ} (hg : |g| ≤ 1) (hh : |h| ≤ 1) :
    ‖(↑(‖z‖^2) : ℂ) * (e x * g * h) - (↑(‖w‖^2) : ℂ) * (e y * g * h)‖ ≤ 3*R := by
  have hR := (norm_nonneg _).trans hd
  have h1 (u : ℝ) : ‖e u * g * h‖ ≤ 1 :=
    mul_bdd (mul_bdd (exp_unit u).le (by rwa [Complex.norm_real,Real.norm_eq_abs]))
      (by rwa [Complex.norm_real,Real.norm_eq_abs])
  rcases he with he|he
  · rw [he,← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_right (abs_nonneg _) (h1 y)).trans
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_sub_comm]
    exact (mul_le_mul (add_le_add hz hw) ((abs_norm_sub_norm_le _ _).trans hd)
      (abs_nonneg _) (by norm_num)).trans (by linarith)
  · apply (norm_sub_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖z‖),
      abs_of_nonneg (sq_nonneg ‖w‖)] at h1 ⊢
    have hw' := (norm_sub_norm_le w z).trans hd
    apply (add_le_add (mul_le_of_le_one_right (sq_nonneg _) (h1 x))
      (mul_le_of_le_one_right (sq_nonneg _) (h1 y))).trans
    nlinarith [norm_nonneg z,norm_nonneg w]

variable {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
    {guard : ZMod p → ℂ} {b : ZMod p → Vec m} {g : ZMod p → ℝ}

lemma integral_shift {M : ℝ} (hb : Stable M b guard) (hc : ∀ h, Congruent γ h (b h))
    (a t v : ZMod p) :
    Nil.integral (b (a+t+v) - b a - (Test.vec γ t + Test.vec γ v)) := by
  intro i
  obtain ⟨u,hu⟩ := hb.1 a t i
  obtain ⟨w,hw⟩ := hb.1 (a+t) v i
  obtain ⟨j,hj⟩ := hc t i
  obtain ⟨k,hk⟩ := hc v i
  obtain ⟨l,hl⟩ := center_congruent (γ i*t)
  obtain ⟨q,hq⟩ := center_congruent (γ i*v)
  refine ⟨j+k-l-q-u-w,?_⟩
  simp only [Pi.add_apply,Pi.sub_apply,Test.vec,Int.cast_sub,Int.cast_add] at hu hw ⊢
  linarith

lemma vec_norm {δ : ℝ} (hδ : 0 ≤ δ) {t : ZMod p}
    (ht : Bohr (Fin.append γ χ) δ t) : ‖Test.vec γ t‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hδ).mpr
  intro i
  simpa only [Fin.append_left,Test.vec,Real.norm_eq_abs] using ht (Fin.castAdd r i)


lemma skew_product (s y g h k : ℝ) :
    e s * ((k:ℂ) * (e y * g * h)) = (k:ℂ) * (e (s+y) * g * h) := by
  rw [exp_add]
  ring

lemma phase_identity (B : Bil m) {a b t v : Vec m} (h : b-a=t+v) :
    -B t a - -B v a =
      (B t v - B v t) + ((B v b - B v v) - (B t b - B t t)) := by
  rw [sub_eq_iff_eq_add.mp h]
  simp only [map_add]
  ring

lemma pointwise (B : Bil m) {M : ℝ} (hb : Stable M b guard)
    (hc : ∀ h, Congruent γ h (b h)) (hg : Glue.unit g)
    (a t v : ZMod p) :
    ‖forward γ B b guard g t a * conj (forward γ B b guard g v a) -
      skew γ B t v * (reflected γ B b guard g v (a+t+v) *
        conj (reflected γ B b guard g t (a+t+v)))‖ ≤
      3*(M*‖Test.vec γ t + Test.vec γ v‖) := by
  have h := hb.2.2.2 _ _ _ (integral_shift hb hc a t v)
  unfold forward reflected skew
  rw [product,product,add_sub_cancel_right,show a+t+v-t = a+v by abel,skew_product]
  exact compare_phase (hb.2.2.1 _) (hb.2.2.1 _) h.1 (h.2.imp_left (phase_identity B))
    (hg _) (hg _)

theorem local_gram [NeZero p] (B : Bil m) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hb : Stable M b guard) (hc : ∀ h, Congruent γ h (b h)) (hg : Glue.unit g)
    {t v : ZMod p} (ht : Bohr (Fin.append γ χ) δ t) (hv : Bohr (Fin.append γ χ) δ v) :
    ‖pair (forward γ B b guard g t) (forward γ B b guard g v) -
      skew γ B t v * pair (reflected γ B b guard g v) (reflected γ B b guard g t)‖ ≤
      6*(M*δ) := by
  have hne := (norm_add_le _ _).trans (add_le_add (vec_norm hδ ht) (vec_norm hδ hv))
  have hr : 3*(M*‖Test.vec γ t + Test.vec γ v‖) ≤ 6*(M*δ) := by
    linarith [mul_le_mul_of_nonneg_left hne hM]
  unfold pair
  conv_lhs =>
    arg 1
    rhs
    arg 2
    rw [← expect_translate (t+v)]
  rw [mul_expect,← expect_sub_distrib]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [add_comm (t+v) a,← add_assoc]
  exact (pointwise B hb hc hg a t v).trans hr

#print axioms local_gram
end Cyclic.Orders.NearFour.Exact.GramPair
end
