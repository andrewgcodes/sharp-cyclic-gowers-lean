import OrdersGowersExactFourSupport
import OrdersGowersExactFourInterfaces
import OrdersOrderedMass

/-! A measured graph gives a weighted average on sufficiently narrow
kernels. Conversely, a large average gives a measured graph at the
kernel support scale. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r n j L i : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {w f : ZMod p → ℝ} {V : Index p → Form m}

def good (j : ℕ) (f : ZMod p → ℝ) (γ : Fin m → ZMod p) (χ : Fin r → ZMod p)
    (V : Index p → Form m) (h : Index p) :=
  eps j ≤ mass f h (Tracks γ χ (2^j) (V h))

def Strong (j : ℕ) (f : ZMod p → ℝ) (γ : Fin m → ZMod p) (χ : Fin r → ZMod p)
    (V : Index p → Form m) := eps j ≤ Cube.pr (good j f γ χ V)

lemma half (j : ℕ) : eps (j+1) = eps j/2 := by rw [eps,eps,pow_succ,div_div]

lemma mass_nn (h : Index p) (P : ZMod p → Prop) : 0 ≤ mass f h P := by
  apply sum_nonneg
  intro ξ _
  split
  · exact Glue.mass_nn _ _ _
  exact le_rfl

lemma mass_le (hf : Glue.unit f) (h : Index p) (P : ZMod p → Prop) :
    mass f h P ≤ 1 := by
  refine le_trans (sum_le_sum ?_) (freqMass_bound hf ![h.1,h.2])
  intro ξ _
  split
  · exact le_rfl
  exact Glue.mass_nn _ _ _

lemma track_mono (h : Index p) (hi : i ≤ j) :
    mass f h (Tracks γ χ (2^i) (V h)) ≤ mass f h (Tracks γ χ (2^j) (V h)) := by
  refine sum_le_sum fun ξ _ => ?_
  split
  next hh =>
    rw [if_pos]
    intro y l v hl hv
    obtain ⟨z,hz⟩ := hh y l v hl hv
    exact ⟨z,hz.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
      ((norm_nonneg l).trans (le_max_left _ _)))⟩
  split
  · exact Glue.mass_nn _ _ _
  exact le_rfl

lemma good.mono {h : Index p} (hg : good i f γ χ V h) (hi : i ≤ j) :
    good j f γ χ V h :=
  (eps_le hi).trans (hg.trans (track_mono h hi))

lemma Strong.mono (h : Strong i f γ χ V) (hi : i ≤ j) : Strong j f γ χ V :=
  (eps_le hi).trans (h.trans (Cube.pr_mono fun _ hg => good.mono hg hi))

theorem mean_lower (hw : Kernel (Fin.append γ χ) n L w) (hf : Glue.unit f)
    (hm : m ≤ 2^j) (hn : 2*(2*j+1)+6 ≤ n) (h : Strong j f γ χ V) :
    eps (2*j+1) ≤ mean γ w f V := by
  let a := 2*j+1
  have he (z : Index p) :
      (if good j f γ χ V z then (1:ℝ) else 0) * eps j - eps a ≤ bias γ w f z (V z) := by
    refine le_trans ?_ (kernel_lower (j:=a) hw hf
      (hm.trans (Nat.pow_le_pow_right (by decide) (by unfold a;omega))) hn z (V z))
    refine sub_le_sub ?_ le_rfl
    split
    next hz =>
      rw [one_mul]
      exact hz.trans (track_mono z (by unfold a;omega))
    rw [zero_mul]
    exact mass_nn _ _
  have hm' := expect_le_expect (s:=univ) (fun i _ => he i)
  rw [expect_sub_distrib,← expect_mul,Fintype.expect_const,← pr_expect] at hm'
  refine le_trans ?_ hm'
  have hj := mul_le_mul_of_nonneg_right (show eps j ≤ _ from h) (eps_pos j).le
  have hv : eps j * eps j = eps (2*j) := by rw [Nat.mul_comm,eps_pow,sq]
  unfold a
  rw [hv] at hj
  rw [half]
  linarith

theorem mean_upper (hw : Kernel (Fin.append γ χ) n L w) (hf : Glue.unit f)
    (hd : m+r ≤ 2^j) (hn : 2*(j+2)+6 ≤ n) (h : eps j ≤ mean γ w f V) :
    Strong (j+2+L+1) f γ χ V := by
  let b := j+2+L+1
  let P := fun z => eps (j+2) ≤ mass f z (Tracks γ χ (2^b) (V z))
  have he (z : Index p) :
      bias γ w f z (V z) ≤ (if P z then (1:ℝ) else 0) + eps (j+2) + eps (j+2) := by
    refine (kernel_upper hw hf (hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      hn z (V z)).trans (add_le_add ?_ le_rfl)
    split
    · exact (mass_le hf _ _).trans (le_add_of_nonneg_right (eps_pos _).le)
    next hz => rw [zero_add]; exact (not_le.mp hz).le
  have hm' := h.trans (expect_le_expect fun i _ => he i)
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,← pr_expect] at hm'
  have hp : eps (j+2) ≤ Cube.pr P := by
    linarith [half (j+1),half j,eps_pos j]
  have hb : j+2 ≤ b := by unfold b; omega
  exact (eps_le hb).trans (hp.trans (Cube.pr_mono fun z hz => (eps_le hb).trans hz))

#print axioms mean_lower
#print axioms mean_upper
end Cyclic.Orders.NearFour.Exact.Test
end
