import OrdersDescentQualitativeNet
import OrdersCoordApprox
import OrdersControlPeriod
import SharpControlPlateau

/-! On a long block the plateau suspension approximates every curve
uniformly in mean. Its decoder varies, but its Lipschitz bound and model
are fixed, so one finite net suffices. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Regular
open Sharp.Obstruction (plateau plateau_cut plateau_mean)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s d p : ℕ} {ε : ℝ}

theorem decoder_block (G : Model d) (hs : G.step = s-1) (hstep : 1 ≤ G.step)
    {L : ℝ} (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ S : Finset (Entry s), ∀ {p : ℕ} [NeZero p], 4/ε ≤ (p:ℝ) →
      ∀ {u : ℤ → Vec d}, G.Curve u → ∀ {F : Vec d → ℂ}, G.Decoder 1 L F →
      ∃ A ∈ S, ∃ g : Cycle A.model p,
        (𝔼 x : ZMod p, ‖F (u x.val) - A.term g x‖) ≤ ε + ε := by
  let B := 4/ε
  have hB : 0 < B := by unfold B; positivity
  have hstep' : (Period.H G).step = s-1 := by
    rw [Period.step_eq, max_eq_right hstep, hs]
  obtain ⟨C,hC,hsusp⟩ := Period.suspend G B L hL
  obtain ⟨S,hS⟩ := linear_cover (Period.H G) hstep' hC he
  refine ⟨S,?_⟩
  intro p _ hp u hu F hF
  obtain ⟨a,F',ha,hF',hblock⟩ := hsusp hu hF (plateau_cut hB.le) (0 : ZMod p) 0
  obtain ⟨A,hA,g,hclose⟩ := hS ha hF'
  let v := fun x : ZMod p => F' ((Period.H G).orbit a x)
  have hv : (𝔼 x : ZMod p, ‖F (u x.val) - v x‖) ≤ ε := by
    have hε : 4/B = ε := by unfold B; field_simp
    refine le_trans ?_ ((plateau_mean hB hp).trans_eq hε)
    apply expect_le_expect
    intro x _
    simp only [v,hblock,sub_zero,Nat.cast_zero,add_zero]
    rw [← one_sub_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hF.1 _)
  refine ⟨A,hA,g,?_⟩
  refine le_trans (expect_le_expect (s := univ) fun x _ =>
    norm_sub_le_norm_sub_add_norm_sub (F (u (x:ZMod p).val)) (v x) (A.term g x)) ?_
  rw [expect_add_distrib]
  exact add_le_add hv (expect_le univ_nonempty fun x _ => hclose x)

theorem Entry.block_cover (A : Entry s) (he : 0 < ε) :
    ∃ S : Finset (Entry s), ∀ {p : ℕ} [NeZero p], 4/(ε/3) ≤ (p:ℝ) →
      ∀ {u : ℤ → Vec A.dim}, A.model.Curve u → ∃ B ∈ S, ∃ g : Cycle B.model p,
        (𝔼 x : ZMod p, ‖A.block u x - B.term g x‖) ≤ ε := by
  by_cases hs : 1 ≤ A.model.step
  · obtain ⟨F,_,⟨L,hL,hF⟩,hclose⟩ :=
      A.model.approximate A.readout A.unit (show 0 < ε/3 by positivity)
    obtain ⟨S,hS⟩ := decoder_block A.model A.step hs hL (show 0 < ε/3 by positivity)
    refine ⟨S,?_⟩
    intro p _ hp u hu
    obtain ⟨B,hB,g,hg⟩ := hS hp hu hF
    refine ⟨B,hB,g,?_⟩
    let v := fun x : ZMod p => F (A.model.project (u x.val))
    have hv : (𝔼 x : ZMod p, ‖A.block u x - v x‖) ≤ ε/3 :=
      expect_le univ_nonempty fun _ _ => hclose _
    refine le_trans (expect_le_expect (s := univ) fun x _ =>
      norm_sub_le_norm_sub_add_norm_sub (A.block u x) (v x) (B.term g x)) ?_
    rw [expect_add_distrib]
    exact (add_le_add hv hg).trans_eq (by ring)
  · refine ⟨{A},?_⟩
    intro p _ _ u _
    let g : Cycle A.model p := ⟨fun _ => 0, A.model.curve_const _, rfl, fun _ _ _ => .refl _⟩
    have h0 (v : Vec A.dim) : v = 0 := A.model.level_end
      (by rw [show A.model.step = 0 by omega]; exact A.model.level_one _)
    refine ⟨A,mem_singleton_self _,g,expect_le univ_nonempty fun x _ => ?_⟩
    change ‖A.readout (A.model.project (u x.val)) - A.readout (A.model.project 0)‖ ≤ ε
    rw [h0 (u x.val),sub_self,norm_zero]
    exact he.le

#print axioms decoder_block
#print axioms Entry.block_cover
end Cyclic.Orders.Nil.Balance
end
