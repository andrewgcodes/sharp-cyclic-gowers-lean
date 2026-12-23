import OrdersShortQuantNodes
import OrdersBinRep
import OrdersQuantDefs
import OrdersDenomMatrixLaw

/-! Polynomial forward estimates for the matrix of right translations.
The interpolation stage and the evaluation stage each incur an exponent
that depends only on the step of the source group. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {M R : ℝ}

lemma quant_base (d : ℕ) (hm : 1 ≤ M) (hr : 1 ≤ R) :
    2*((d:ℝ)+1) ≤ 2*((d:ℝ)+1)*M*R ∧
    M ≤ 2*((d:ℝ)+1)*M*R ∧ R ≤ 2*((d:ℝ)+1)*M*R := by
  have hh : 1 ≤ 2*((d:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hm' := le_mul_of_one_le_right (by positivity : 0 ≤ 2*((d:ℝ)+1)) hm
  have hr' := le_mul_of_one_le_right (by positivity : 0 ≤ 2*((d:ℝ)+1)*M) hr
  exact ⟨hm'.trans hr',(le_mul_of_one_le_left (by positivity) hh).trans hr',
    le_mul_of_one_le_left (by positivity) (hh.trans hm')⟩

def rawExp (k : ℕ) : ℕ :=
  let w := (k+1)*(k+1)
  let u := 1+w
  w+(1+(1+u)*k+u)

lemma rawExp_pos (k : ℕ) : 1 ≤ rawExp k := by unfold rawExp; dsimp; omega

private lemma node_range {A : ℝ} (hA : 2 ≤ A) (a : Index G) :
    ‖node a‖ ≤ A^(G.step+1) := by
  have hk : G.step ≤ (2:ℕ)^(G.step+1) :=
    le_trans (Nat.le_succ _) (Nat.lt_two_pow_self.le)
  exact (node_norm a).trans ((show (G.step:ℝ) ≤ (2:ℝ)^(G.step+1) by exact_mod_cast hk).trans
    (pow_le_pow_left₀ (by positivity) hA _))

theorem rho_estimate (h : G.ChartBound M) (hr : 1 ≤ R)
    {x y : Vec d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (a b : Index G) :
    |rho G x a b| ≤ (2*((d:ℝ)+1)*M*R)^(rawExp G.step) ∧
    |rho G x a b - rho G y a b| ≤ (2*((d:ℝ)+1)*M*R)^(rawExp G.step) * ‖x-y‖ := by
  let A := 2*((d:ℝ)+1)*M*R
  let w := (G.step+1)*(G.step+1)
  let u := 1+w
  let r := A^(G.step+1)
  let U := A^u
  obtain ⟨ha,hm,hR⟩ := quant_base d h.one hr
  have ha₂ : 2 ≤ A := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d]) ha
  have ha₁ : 1 ≤ A := by linarith
  have had : (d:ℝ) ≤ A := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) d]) ha
  have hrr : R ≤ r := hR.trans (le_self_pow₀ ha₁ (by omega))
  have hr₁ : 1 ≤ r := hr.trans hrr
  have hU : 1 ≤ U := one_le_pow₀ ha₁
  have hM : 1 ≤ M := h.one
  have hmu : M*r^(G.step+1) ≤ U := by
    dsimp only [U,u,w,r]
    rw [pow_add A 1,pow_one,pow_mul A]
    gcongr
  have hml : M*r^G.step ≤ U :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (Nat.le_succ _))
      (zero_le_one.trans hM)).trans hmu
  have hmul (v : Index G) {z : Vec d} (hz : ‖z‖ ≤ R) : ‖G.mul (node v) z‖ ≤ U :=
    (h.mul_bound r hr₁ _ _ (node_range ha₂ v) (hz.trans hrr)).trans hmu
  have hdif (v : Index G) :
      ‖G.mul (node v) x - G.mul (node v) y‖ ≤ U * ‖x-y‖ := by
    have ht := h.mul r hr₁ (node v) x (node v) y (node_range ha₂ v)
      (hx.trans hrr) (node_range ha₂ v) (hy.trans hrr)
    rw [sub_self,norm_zero,max_eq_right (norm_nonneg _)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hml (norm_nonneg _))
  let L := A^(1+(1+u)*G.step+u)
  have hpow : (2*U)^G.step ≤ A^((1+u)*G.step) := by
    rw [pow_mul,pow_add,pow_one]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ha₂ (by positivity)) _
  have hprod : L = A * A^((1+u)*G.step) * U := by
    dsimp only [L,U]
    rw [pow_add,pow_add,pow_one]
  have hbound (v : Index G) : |translated G x b (node v)| ≤ L := by
    apply (mon_estimate G hU (hmul v hx) (hmul v hx) b).1.trans
    rw [hprod]
    exact (hpow.trans (le_mul_of_one_le_left (by positivity) ha₁)).trans
      (le_mul_of_one_le_right (by positivity) hU)
  have hlip (v : Index G) :
      |translated G x b (node v) - translated G y b (node v)| ≤ L * ‖x-y‖ := by
    apply (mon_estimate G hU (hmul v hx) (hmul v hy) b).2.trans
    rw [hprod,mul_assoc (A * _)]
    exact mul_le_mul (mul_le_mul had hpow (by positivity) (by positivity)) (hdif v)
      (norm_nonneg _) (by positivity)
  have hLL : 0 ≤ L := by rw [hprod];positivity
  have hzero : Represents G (fun _ => 0) (fun _ => 0) := fun _ => by simp
  have hb := (column G x b).stability hzero ha hLL
    (fun v => by simpa using hbound v) a
  have hl := (column G x b).stability (column G y b) ha
    (mul_nonneg hLL (norm_nonneg _)) hlip a
  change |rho G x a b| ≤ A^(w+(1+(1+u)*G.step+u)) ∧
    |rho G x a b - rho G y a b| ≤ A^(w+(1+(1+u)*G.step+u))*‖x-y‖
  rw [pow_add _ w,mul_assoc]
  exact ⟨by simpa only [sub_zero] using hb,hl⟩

theorem rho_lip (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ {M : ℝ}, G.ChartBound M → ∀ R : ℝ, 1 ≤ R → ∀ x y : Vec d, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ∀ a b : Index G, |rho G x a b - rho G y a b| ≤ (2*((d:ℝ)+1)*M*R)^C * ‖x-y‖ := by
  refine ⟨rawExp k,rawExp_pos k,?_⟩
  intro d G hk M h R hr x y hx hy a b
  subst k
  exact (rho_estimate h hr hx hy a b).2

theorem rho_bound (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ {M : ℝ}, G.ChartBound M → ∀ R : ℝ, 1 ≤ R → ∀ x : Vec d, ‖x‖ ≤ R →
      ∀ a b : Index G, |rho G x a b| ≤ (2*((d:ℝ)+1)*M*R)^C := by
  refine ⟨rawExp k,rawExp_pos k,?_⟩
  intro d G hk M h R hr x hx a b
  subst k
  exact (rho_estimate h hr hx hx a b).1

theorem raw_estimate (h : G.ChartBound M) (hr : 1 ≤ R)
    {x y : Vec d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖Tri.pack (grade G) (rho G x)‖ ≤ (2*((d:ℝ)+1)*M*R)^(rawExp G.step) ∧
    ‖Tri.pack (grade G) (rho G x) - Tri.pack (grade G) (rho G y)‖ ≤
      (2*((d:ℝ)+1)*M*R)^(rawExp G.step) * ‖x-y‖ := by
  have hm := h.one
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (rho_estimate h hr hx hy (Tri.order (grade G) i).val.1
      (Tri.order (grade G) i).val.2).1
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (rho_estimate h hr hx hy (Tri.order (grade G) i).val.1
      (Tri.order (grade G) i).val.2).2

theorem raw_lip (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Model d), G.step = k →
      ∀ {M : ℝ}, G.ChartBound M → ∀ R : ℝ, 1 ≤ R → ∀ x y : Vec d, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖Tri.pack (grade G) (rho G x) - Tri.pack (grade G) (rho G y)‖ ≤
        (2*((d:ℝ)+1)*M*R)^C * ‖x-y‖ := by
  refine ⟨rawExp k,rawExp_pos k,?_⟩
  intro d G hk M h R hr x y hx hy
  subst k
  exact (raw_estimate h hr hx hy).2

#print axioms rho_estimate
#print axioms raw_lip
end Cyclic.Orders.Nil.Bin
end
