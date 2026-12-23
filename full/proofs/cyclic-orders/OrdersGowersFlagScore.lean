import OrdersGowersFlagWeights
import OrdersOrderedMass

/-! Extract an event of popular fourth mass from a weighted average,
and conversely. This stage does not use the origin of the signals. -/
noncomputable section
namespace Cyclic.Orders.Flag.Weights
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] [Nonempty I] {p m d n L j i : ℕ} [NeZero p]
  {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {g : I → ZMod p → ℂ} {w : ZMod p → ℝ} {V : I → Vec m →ₗ[ℝ] ℝ}

def good (j : ℕ) (g : I → ZMod p → ℂ) (γ : Fin m → ZMod p) (χ : Fin d → ZMod p)
    (V : I → Vec m →ₗ[ℝ] ℝ) (x : I) :=
  eps j ≤ amount (g x) (Tracks γ χ (2^j) (V x))

def Strong (j : ℕ) (g : I → ZMod p → ℂ) (γ : Fin m → ZMod p) (χ : Fin d → ZMod p)
    (V : I → Vec m →ₗ[ℝ] ℝ) := eps j ≤ Cube.pr (good j g γ χ V)

def score (γ : Fin m → ZMod p) (w : ZMod p → ℝ)
    (g : I → ZMod p → ℂ) (V : I → Vec m →ₗ[ℝ] ℝ) :=
  𝔼 x, weighted γ w (fun ξ => ‖hat (g x) ξ‖^4) (V x)

omit [Fintype I] [Nonempty I] in
lemma track_mono (x : I) (hi : i ≤ j) :
    amount (g x) (Tracks γ χ (2^i) (V x)) ≤ amount (g x) (Tracks γ χ (2^j) (V x)) := by
  apply amount_mono
  intro ξ hh y l v hl hv
  obtain ⟨z,hz⟩ := hh y l v hl hv
  exact ⟨z,hz.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
    ((norm_nonneg l).trans (le_max_left _ _)))⟩

omit [Fintype I] [Nonempty I] in
lemma good.mono {x : I} (hg : good i g γ χ V x) (hi : i ≤ j) :
    good j g γ χ V x :=
  (eps_le hi).trans (hg.trans (track_mono x hi))

lemma Strong.mono (h : Strong i g γ χ V) (hi : i ≤ j) : Strong j g γ χ V :=
  (eps_le hi).trans (h.trans (Cube.pr_mono fun _ hg => good.mono hg hi))

lemma Strong.restrict {W : I → Vec m →ₗ[ℝ] ℝ} (hi : i ≤ j)
    {E : I → Prop} (he : eps j ≤ Cube.pr E) (hc : ∀ x, E x → good i g γ χ V x ∧ V x = W x) :
    Strong j g γ χ W := by
  refine he.trans (Cube.pr_mono fun x hx => ?_)
  obtain ⟨hv,hw⟩ := hc x hx
  apply good.mono _ hi
  unfold good
  rw [← hw]
  exact hv

theorem score_lower (hw : Kernel (Fin.append γ χ) n L w) (hg : ∀ x, Bdd (g x))
    (hm : m ≤ 2^j) (hn : 2*(2*j+1)+6 ≤ n) (h : Strong j g γ χ V) :
    eps (2*j+1) ≤ score γ w g V := by
  let a := 2*j+1
  have he (x : I) : (if good j g γ χ V x then (1:ℝ) else 0) * eps j - eps a ≤
      weighted γ w (fun ξ => ‖hat (g x) ξ‖^4) (V x) := by
    refine le_trans ?_ (lower (j:=a) hw (hg x)
      (hm.trans (Nat.pow_le_pow_right (by decide) (by unfold a;omega))) hn (V x))
    refine sub_le_sub ?_ le_rfl
    split
    next hx =>
      rw [one_mul]
      exact hx.trans (track_mono x (by unfold a;omega))
    rw [zero_mul]
    exact amount_nonneg _
  have hm' := expect_le_expect (s:=univ) (fun i _ => he i)
  rw [expect_sub_distrib,← expect_mul,Fintype.expect_const,← pr_expect] at hm'
  refine le_trans ?_ hm'
  have hj := mul_le_mul_of_nonneg_right (show eps j ≤ _ from h) (eps_pos j).le
  have hv : eps j * eps j = eps (2*j) := by rw [Nat.mul_comm,eps_pow,sq]
  have hh : eps a = eps (2*j)/2 := by unfold a; rw [eps,eps,pow_succ,div_div]
  rw [hv] at hj
  unfold a at *
  linarith

theorem score_upper (hw : Kernel (Fin.append γ χ) n L w) (hg : ∀ x, Bdd (g x))
    (hd : m+d ≤ 2^j) (hn : 2*(j+2)+6 ≤ n) (h : eps j ≤ score γ w g V) :
    Strong (j+2+L+1) g γ χ V := by
  let b := j+2+L+1
  let P := fun x => eps (j+2) ≤ amount (g x) (Tracks γ χ (2^b) (V x))
  have he (x : I) :
      weighted γ w (fun ξ => ‖hat (g x) ξ‖^4) (V x) ≤
        (if P x then (1:ℝ) else 0) + eps (j+2) + eps (j+2) := by
    refine (upper hw (hg x) (hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      hn (V x)).trans (add_le_add ?_ le_rfl)
    split
    · exact (amount_le (hg x) _).trans (le_add_of_nonneg_right (eps_pos _).le)
    next hx => rw [zero_add]; exact (not_le.mp hx).le
  have hm' := h.trans (expect_le_expect fun i _ => he i)
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,← pr_expect] at hm'
  have half (a : ℕ) : eps (a+1) = eps a / 2 := by rw [eps,eps,pow_succ,div_div]
  have hp : eps (j+2) ≤ Cube.pr P := by linarith [half (j+1),half j,eps_pos j]
  have hb : j+2 ≤ b := by unfold b; omega
  exact (eps_le hb).trans (hp.trans (Cube.pr_mono fun x hx => (eps_le hb).trans hx))

#print axioms score_lower
#print axioms score_upper
end Cyclic.Orders.Flag.Weights
end
