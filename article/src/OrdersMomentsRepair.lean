import OrdersMomentsMode

/-! Exact split repair with error linear in the input error. There is no
symmetry assumption and no dependence on the size of the target. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k : ℕ} {H A : Type} [AddCommGroup H] [AddCommGroup A] [Fintype H]

lemma mode_exact {s : Word k} {W R : Params k H → A}
    (hr : ∀ c, pr (fun t => predict s W c t ≠ R c) ≤ 1/4) :
    ∀ i c b, Split s R i c b := by
  intro i c b
  have ht := (pr_shift_sub (fun t => predict s W (tail i c b) t ≠ R (tail i c b))
    (pin i (c.1 i))).le.trans (hr _)
  obtain ⟨t,h₁,h₂,h₃⟩ := union3 (hr (grow i c b)) (hr c) ht (by norm_num)
  simp only [ne_eq,not_not] at h₁ h₂ h₃
  unfold Split
  rw [← h₁,← h₂,← h₃,predict_grow]

lemma mode_loss {X Y A : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f g : X → A} {Q : X → Y → A} {ε : ℝ}
    (hm : ∀ x, pr (fun t => Q x t ≠ f x) ≤ 1/4)
    (hq : pr (fun z : X × Y => Q z.1 z.2 ≠ g z.1) ≤ ε) :
    pr (fun x => f x ≠ g x) ≤ 2*ε := by
  have h (x) (hx : f x ≠ g x) : 1/2 ≤ pr (fun t => Q x t ≠ g x) := by
    refine le_trans ?_ (pr_mono (P := fun t => ¬(Q x t ≠ f x)) ?_)
    · rw [pr_not]
      linarith [hm x]
    intro t ht htg
    exact hx ((not_not.mp ht).symm.trans htg)
  have hh := (pr_partial (fun x => f x ≠ g x) (fun x t => Q x t ≠ g x) h).trans hq
  linarith

lemma predict_compare {s : Word k} {r W : Params k H → A} {η ε : ℝ}
    (hη : 0 ≤ η) (hr : Approx s r η) (hw : pr (fun c => W c ≠ r c) ≤ ε) :
    pr (fun z : Params k H × Steps k H => predict s W z.1 z.2 ≠ r z.1) ≤
      volume k * ε + volume k * η := by
  have h (u : Word k) := (pr_move u (fun c => W c ≠ r c)).le.trans hw
  have ha := pr_union_bound h
  rw [size_word] at ha
  refine combine ha (predict_bound hη hr) ?_
  intro z hz hu
  push Not at hz hu ⊢
  exact (signed_congr (fun u _ => hz u)).trans hu

def threshold (k : ℕ) := 1 / (4 * (k+1) * volume k)
def repairCost (k : ℕ) := 2 * (volume k * (k / threshold k) + volume k)

lemma threshold_pos (k : ℕ) : 0 < threshold k := by
  unfold threshold volume
  positivity

lemma threshold_small (k : ℕ) : k * (volume k * threshold k) ≤ 1/4 := by
  have hp := volume_pos k
  unfold threshold
  field_simp
  linarith

lemma repairCost_pos (k : ℕ) : 0 < repairCost k := by
  have ht := threshold_pos k
  have hv := volume_pos k
  unfold repairCost
  positivity

theorem repair {s : Word k} {r : Params k H → A} {η : ℝ} (hη : 0 ≤ η)
    (hr : Approx s r η) (hsmall : k * (volume k * η) ≤ threshold k) :
    ∃ (W : Params k H → A) (v : Params k H → Steps k H) (R : Params k H → A),
      Anchored s r W (threshold k) ∧ (∀ c, R c = predict s W c (v c)) ∧
      (∀ i c b, Split s R i c b) ∧ pr (fun c => R c ≠ r c) ≤ repairCost k * η := by
  obtain ⟨W,hw,hwr⟩ := anchor hη (threshold_pos k) hr hsmall
  obtain ⟨v,hv⟩ := select hw
  let R := fun c => predict s W c (v c)
  have hm (c) : pr (fun t => predict s W c t ≠ R c) ≤ 1/4 :=
    (hv c).trans (threshold_small k)
  refine ⟨W,v,R,hw,fun _ => rfl,mode_exact hm,?_⟩
  refine (mode_loss hm (predict_compare hη hr hwr)).trans_eq ?_
  unfold repairCost
  ring

#print axioms repair
end Cyclic.Orders.Moments
end
