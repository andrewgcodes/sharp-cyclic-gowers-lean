import OrdersNetworkExactFourReturnTone

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d n L : ℕ} [NeZero p] {w : ZMod p → ℝ} {γ : Fin d → ZMod p}
namespace Smoothing

variable {f : ZMod p → ℝ} {B : Fin 4 → ZMod p → ℂ}
  {S : Pair p × ZMod p → Prop} {P : Pair p → ZMod p → Prop}

def sample (w : ZMod p → ℝ) (f : ZMod p → ℝ) (B : Fin 4 → ZMod p → ℂ)
    (h : Pair p) (x b : ZMod p) :=
  trial w (fun v => (faceFn f ![h.1,h.2] v:ℂ)) (Cubic.mixed B h) x b

lemma sample_at (w : ZMod p → ℝ) (f : ZMod p → ℝ) (B : Fin 4 → ZMod p → ℂ)
    (h : Pair p) (x b : ZMod p) :
    sample w f B h x b = smooth w (Cubic.mixed (erase f B (-b)) h) (x+b) := by
  simp only [sample,trial,smooth,mixed_erase]
  apply expect_congr rfl
  intro y _
  rw [show -b+(x+b+y)=x+y by abel,add_right_comm x b y]

lemma sample_lower (hw : Kernel γ n L w) (hn : 4 ≤ n) (hb : ∀ i, Bdd (B i))
    (h : Pair p) (x : ZMod p) (T : ZMod p → Prop)
    (hm : eps n ≤ mass f h T) (hx : ‖Cubic.mixed B h x‖ = 1)
    (ht : ∀ ξ, T ξ → ∀ y, Bohr γ (eps n) y →
      ‖Cubic.mixed B h (x+y)-Cubic.mixed B h x * chi ξ y‖ ≤ 1/10) :
    eps n/4 ≤ 𝔼 b, ‖sample w f B h x b‖^2 := by
  rw [← parseval]
  apply le_trans (div_le_div_of_nonneg_right hm (by norm_num : (0:ℝ) ≤ 4))
  rw [mass,Finset.sum_div]
  refine sum_le_sum fun ξ _ => ?_
  change _ ≤ ‖hat (trial w (fun v => (faceFn f ![h.1,h.2] v:ℂ)) (Cubic.mixed B h) x) ξ‖^2
  rw [trial_hat,norm_mul,norm_mul,norm_chi,mul_one,mul_pow]
  by_cases he : T ξ
  · rw [if_pos he,freqMass,Gowers.spectrum,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hh := response_good hw hn (mixed_bound hb h) hx (ht ξ he)
    exact le_trans (by norm_num : (1:ℝ)/4 ≤ (1/2)^2)
      (pow_le_pow_left₀ (by norm_num) hh _)
  rw [if_neg he,zero_div]
  positivity

lemma translate (hw : Kernel γ n L w) (hn : 4 ≤ n) (hb : ∀ i, Bdd (B i))
    (hs : eps n ≤ Cube.pr S)
    (h : ∀ z, S z → eps n ≤ mass f z.1 (P z.1) ∧ ‖Cubic.mixed B z.1 z.2‖ = 1 ∧
      ∀ ξ, P z.1 ξ → ∀ y, Bohr γ (eps n) y →
        ‖Cubic.mixed B z.1 (z.2+y) - Cubic.mixed B z.1 z.2 * chi ξ y‖ ≤ 1/10) :
    ∃ a, eps (3*n) ≤ score w (erase f B a) := by
  have h₀ : eps (3*n) ≤ eps n * (eps n/4) := by
    rw [show 3*n=n*3 by omega,eps_pow,pow_succ,sq]
    have hl := (eps_le (show 2 ≤ n by omega)).trans (by norm_num [eps] : eps 2 ≤ 1/4)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (eps_pos n).le)
      (eps_pos n).le).trans_eq (by ring)
  have hl : eps (3*n) ≤ 𝔼 z : Pair p × ZMod p, 𝔼 b, ‖sample w f B z.1 z.2 b‖^2 := by
    apply h₀.trans
    apply (mul_le_mul_of_nonneg_right hs (div_nonneg (eps_pos _).le (by norm_num))).trans
    rw [pr_expect,expect_mul]
    refine expect_le_expect fun z _ => ?_
    by_cases hz : S z
    · obtain ⟨hm,hx,ht⟩ := h z hz
      rw [if_pos hz,one_mul]
      exact sample_lower hw hn hb _ _ _ hm hx ht
    rw [if_neg hz,zero_mul]
    exact expect_nonneg fun _ _ => sq_nonneg _
  rw [expect_comm] at hl
  obtain ⟨b,_,hb'⟩ := exists_le_of_le_expect univ_nonempty hl
  refine ⟨-b,hb'.trans_eq ?_⟩
  rw [← univ_product_univ,expect_product]
  refine expect_congr rfl fun v _ => ?_
  exact Fintype.expect_equiv (Equiv.addRight b) _ _ (fun x => by
    rw [sample_at];rfl)

#print axioms translate
end Smoothing
end Cyclic.Orders.NearFour.Exact.Cubic
end
