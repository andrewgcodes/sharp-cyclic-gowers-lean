import OrdersAgreementDefs
import OrdersDenomBalanceTruncate
import OrdersLayersQuantBox

/-! Truncation of nil-polynomials. Projection preserves unit-box bounds.
A line estimate at the smaller step recovers the correct exponent on every
larger box. The final real polynomial coefficients are unrestricted. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance.Trunc
open LineBound
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (k : ℕ)

lemma drop_norm (x : Vec d) : ‖drop G k x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (key G k i)

lemma pad_norm (x : Vec (dim G k)) : ‖pad G k x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  by_cases hi : G.w i < k
  · obtain ⟨j,rfl⟩ := key_surj G k i hi
    rw [pad_key]
    exact norm_le_pi_norm x j
  rw [pad_high G k x hi,norm_zero]
  exact norm_nonneg _

private lemma line_deg (x v : Vec d) (i : Fin d) :
    realCurve.deg (G.w i) (fun t : ℝ => (x + t • v) i) := by
  have h : realCurve.deg (G.w i) (fun t : ℝ => t * v i) := by
    simpa only [id_eq,mul_comm (v i)] using
      realCurve.mono (G.positive i) (realCurve.scale (v i) realCurve_id)
  exact realCurve.add (realCurve.mono (Nat.zero_le _) (realCurve.const (x i))) h

private lemma chart_of_ball {M : ℝ} (hM : 1 ≤ M)
    (hmul : Ball (fun z : Vec d × Vec d => G.mul z.1 z.2) M)
    (hinv : Ball G.inv M) : G.ChartBound (lipCost G.step * M) := by
  have hm : Poly G.step (fun z : Vec d × Vec d => G.mul z.1 z.2) := by
    intro x v i
    exact realCurve.mono (G.degree i)
      (PolynomialOps.prod realCurve (G := G) (p := fun t : ℝ => x.1 + t • v.1)
        (q := fun t : ℝ => x.2 + t • v.2) (line_deg G _ _) (line_deg G _ _) i)
  have hi : Poly G.step G.inv := by
    intro x v i
    exact realCurve.mono (G.degree i)
      (PolynomialOps.inv realCurve (G := G) (p := fun t : ℝ => x + t • v) (line_deg G _ _) i)
  have hp := zero_le_one.trans hM
  refine ⟨one_le_mul_of_one_le_of_one_le (lipCost_one _) hM,?_,fun _ hr => hi.lip hp hinv hr⟩
  intro R hR x y x' y' hx hy hx' hy'
  exact hm.lip hp hmul hR (x,y) (x',y') (by rw [Prod.norm_def]; exact max_le hx hy)
    (by rw [Prod.norm_def]; exact max_le hx' hy')

theorem chart {M : ℝ} (h : G.ChartBound M) :
    (model G k).ChartBound (lipCost (k-1) * M) := by
  apply chart_of_ball _ h.one
  · intro z hz
    rw [Prod.norm_def,max_le_iff] at hz
    have hq := h.mul_bound 1 le_rfl _ _ ((pad_norm G k z.1).trans hz.1) ((pad_norm G k z.2).trans hz.2)
    exact (drop_norm G k _).trans (by simpa using hq)
  · intro z hz
    have he := drop_inv G k (pad G k z)
    rw [drop_pad] at he
    rw [← he]
    have hq := h.inv_bound 1 le_rfl _ ((pad_norm G k z).trans hz)
    exact (drop_norm G k _).trans (by simpa using hq)

theorem form {j : ℕ} {f : Vec d → ℝ} (hf : Bin.Form G j f) (hj : j < k) :
    ∃ F, Bin.Form (model G k) j F ∧ ∀ x, f x = F (drop G k x) := by
  induction hf with
  | const r => exact ⟨_,.const r,fun _ => rfl⟩
  | add _ _ ih ig =>
    obtain ⟨F,hF,h⟩ := ih hj
    obtain ⟨R,hR,r⟩ := ig hj
    exact ⟨_,hF.add hR,fun x => congrArg₂ (· + ·) (h x) (r x)⟩
  | var i _ ih =>
    obtain ⟨F,hF,h⟩ := ih (by omega)
    obtain ⟨i,rfl⟩ := key_surj G k i (by omega)
    exact ⟨_,hF.var i,fun x => congrArg (fun r => x (key G k i) * r) (h x)⟩
  | mono he _ ih =>
    obtain ⟨F,hF,h⟩ := ih (he.trans_lt hj)
    exact ⟨_,hF.mono he,h⟩

end Cyclic.Orders.Nil.Balance.Trunc

namespace Cyclic.Orders.Agreement
open Nil Nil.LineBound
open Nil.Balance.Trunc
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {L : ℕ}

theorem NP.zero_const {f : H → ℝ} (hf : NP 0 L f) (x : H) : f x = f 0 := by
  obtain ⟨d,_,G,hs,_,g,_,_,F,_,he⟩ := hf
  rw [he,he]
  apply congrArg F
  funext i
  have h := (G.positive i).trans (G.degree i)
  omega

theorem NP.of_form (j : ℕ) : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {H : Type} [AddCommGroup H] {L d : ℕ}, 2 ≤ L → d ≤ L →
      ∀ {G : Model d}, G.ChartBound ((2:ℝ)^L) →
        ∀ {g : H → Vec d}, G.Polynomial g → (∀ x, ‖g x‖ ≤ (2:ℝ)^L) →
          ∀ {F : Vec d → ℝ}, Bin.Form G j F → NP j (L^C) (fun x => F (g x)) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (lipCost j) (by norm_num : (1:ℝ) < 2)
  refine ⟨n+1,by omega,?_⟩
  intro H inst L d hL hd G hc g hg hb F hF
  have hd' : dim G (j+1) ≤ d :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin d)
  have hsize : n + L ≤ L^(n+1) := by
    have hn' : n+1 ≤ L^n := Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left hL n)
    rw [pow_succ]
    exact (show n + L ≤ (n+1)*L by nlinarith).trans (Nat.mul_le_mul_right L hn')
  have hcost : lipCost j * (2:ℝ)^L ≤ 2^(L^(n+1)) := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hsize)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hn.le (by positivity)
  obtain ⟨P,hP,hp⟩ := form G (j+1) hF (Nat.lt_succ_self _)
  refine ⟨_,(hd'.trans hd).trans (by omega : L ≤ L^(n+1)),model G (j+1),rfl,
    (chart G (j+1) hc).mono hcost,_,(projection G (j+1)).polynomial hg,?_,P,hP,fun x => hp (g x)⟩
  intro x
  exact ((drop_norm G (j+1) _).trans (hb x)).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))

#print axioms NP.zero_const
#print axioms NP.of_form
end Cyclic.Orders.Agreement
