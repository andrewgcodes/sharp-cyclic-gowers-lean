import OrdersUnitsTransModel
import OrdersNetworkQuantCost
import OrdersLayersQuant

/-! The bit cost of the full module, including both chart changes,
is polynomial in the input budget at fixed degree. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Trans
open Nil Nil.Bin Finset
open Nil.Quant (act cap cap_mono absorb unitCost unitExponent cap_eight cap_basic)
open scoped Classical
set_option autoImplicit false
variable {d D L : ℕ} {G : Model d}

lemma raw_unit (h : G.step < D) {M : ℝ} (hG : G.ChartBound M) (x y : Vec (dim G))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖(raw h).mul x y‖ ≤ unitCost G M := by
  have hp := zero_le_one.trans hG.one
  apply (pi_norm_le_iff_of_nonneg (by unfold unitCost; positivity)).mpr
  refine keys G D ?_
  rintro (i|a)
  · change ‖base G D (op G D x y) i‖ ≤ _
    rw [base_op]
    apply (norm_le_pi_norm _ _).trans
    refine (hG.mul_bound 1 le_rfl _ _ ((base_norm G D x).trans hx) ((base_norm G D y).trans hy)).trans ?_
    simp only [mul_one,one_pow,unitCost]
    exact le_trans (le_add_of_nonneg_right (by norm_num)) (le_add_of_nonneg_right (by positivity))
  · change |op G D x y (key G D (.inr a))| ≤ _
    rw [op,pack_right,Pi.add_apply,Quant.act_apply]
    apply (abs_add_le _ _).trans
    unfold unitCost
    refine add_le_add ((coeff_bound G D x _).trans (hx.trans (le_add_of_nonneg_left hp))) ?_
    apply (abs_sum_le_sum_abs _ _).trans
    have he (b : Index G) : |rho G (base G D x) a b * coeff G D y b| ≤
        (2*((d:ℝ)+1)*M)^(rawExp G.step) := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ((coeff_bound G D y b).trans hy)).trans ?_
      simpa only [mul_one] using
        (rho_estimate hG (R:=1) le_rfl ((base_norm G D x).trans hx)
          ((base_norm G D x).trans hx) a b).1
    apply (sum_le_sum (s:=univ) (fun b _ => he b)).trans
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast index_card G) (by positivity)

lemma dim_power (G : Model d) (hL : 2 ≤ L) (hd : d ≤ L) :
    dim G ≤ L^(2*(G.step+1)+1) := by
  have hh : d+1 ≤ L^2 := by nlinarith
  have h₁ : 1 ≤ L := by omega
  have ha : (d+1)^G.step ≤ L^(2*(G.step+1)) :=
    (Nat.pow_le_pow_left hh _).trans (by rw [pow_mul];exact Nat.pow_le_pow_right (by positivity) (by omega))
  have hb : d ≤ L^(2*(G.step+1)) := hd.trans (Nat.le_self_pow (by omega) _)
  refine (dim_le G).trans ?_
  rw [pow_succ]
  exact (Nat.add_le_add hb ha).trans (by rw [← Nat.mul_two];exact Nat.mul_le_mul_left _ hL)

lemma change_bound {a b u : ℕ} (hL : 2 ≤ L) {f : Vec u → Vec u}
    (h0 : f 0 = 0)
    (hb : ∀ R : ℝ, 1 ≤ R → ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖f x - f y‖ ≤ cap L a * R^D * ‖x-y‖) (x : Vec u) (hx : ‖x‖ ≤ cap L b) :
    ‖f x‖ ≤ cap L (a + b + (D+2)) := by
  let M := cap L (a+b)
  have ha : cap L a ≤ M := cap_mono hL (by omega)
  have hc : cap L b ≤ M := cap_mono hL (by omega)
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hn := zero_le_one.trans hM
  have he := hb M hM x 0 (hx.trans hc) (by simpa only [norm_zero])
  rw [h0,sub_zero,sub_zero] at he
  apply he.trans
  refine le_trans (b := M * M^D * M) ?_ ?_
  · exact mul_le_mul (mul_le_mul_of_nonneg_right ha (pow_nonneg hn _)) (hx.trans hc)
      (norm_nonneg _) (by positivity)
  rw [mul_comm M (M^D),← pow_succ,← pow_succ]
  exact absorb hL _ _

theorem budget (e D : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {L d : ℕ}, 2 ≤ L → d ≤ L → ∀ (G : Model d), G.step = e →
      ∀ h : G.step < D, G.ChartBound ((2:ℝ)^L) →
      dim G ≤ L^c ∧ (group h).ChartBound (cap L c) ∧
      (∀ b x, ‖x‖ ≤ cap L b → ‖(raw h).encode x‖ ≤ cap L (b+c)) ∧
      (∀ b x, ‖x‖ ≤ cap L b → ‖(raw h).decode x‖ ≤ cap L (b+c)) := by
  obtain ⟨v,hv,ht⟩ := Raw.chartBound_poly_all D
  let u := max (2*(e+1)+1) (2+unitExponent e)
  let c := u+v+(D+2)
  have hu : 2 ≤ u := by unfold u;omega
  refine ⟨c,by unfold c;omega,?_⟩
  intro L d hL hd G hs h hg
  have h₁ : 1 ≤ L := by omega
  have hinit := cap_eight hL
  have hd' := cap_basic hL hd
  have hb : (2:ℝ)^L ≤ cap L 2 := pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow (by decide) _)
  have hdim : dim G ≤ L^u := by
    apply (dim_power G hL hd).trans
    rw [hs]
    exact Nat.pow_le_pow_right h₁ (le_max_left _ _)
  have hc : unitCost G (cap L 2) ≤ cap L u := by
    apply (Quant.unit_le _ hinit (by linarith)).trans
    rw [hs]
    exact (absorb hL _ _).trans (cap_mono hL (le_max_right _ _))
  have hm : 2 ≤ cap L u := (by norm_num : (2:ℝ) ≤ 8).trans (hinit.trans (cap_mono hL hu))
  have hdim' : (dim G : ℝ) ≤ cap L u := by
    unfold cap
    exact_mod_cast hdim.trans (Nat.lt_two_pow_self (n := L^u)).le
  obtain ⟨hc',hen,hde⟩ := ht hm hdim' (raw h) rfl
    (fun x y hx hy => (raw_unit h (hg.mono hb) x y hx hy).trans hc)
  have hcost : (cap L u)^v ≤ cap L (u+v) := absorb hL _ _
  refine ⟨hdim.trans (Nat.pow_le_pow_right h₁ (by unfold c;omega)),
    hc'.mono (hcost.trans (cap_mono hL (by unfold c;omega))),?_,?_⟩
  · intro b x hx
    rw [show b+c = (u+v)+b+(D+2) by unfold c;omega]
    apply change_bound hL (raw h).encode_zero _ x hx
    intro R hR x y h₁ h₂
    have h₀ := zero_le_one.trans hR
    exact (hen R hR _ _ h₁ h₂).trans (by gcongr)
  intro b x hx
  rw [show b+c = (u+v)+b+(D+2) by unfold c;omega]
  apply change_bound hL (raw h).decode_zero _ x hx
  intro R hR x y h₁ h₂
  have h₀ := zero_le_one.trans hR
  exact (hde R hR _ _ h₁ h₂).trans (by gcongr)

#print axioms budget
end Cyclic.Orders.Agreement.Trans
end
