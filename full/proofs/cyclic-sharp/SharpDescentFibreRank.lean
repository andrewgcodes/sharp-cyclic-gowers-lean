import SharpDescentFibreMoment
import SharpDescentFibreBridge
import SharpShortSelect

/-! A single low-rank set works simultaneously for all measurable
additive parametrizations annihilating its frequencies. -/
noncomputable section
namespace Cyclic.Sharp.Fibre
open MeasureTheory UnitAddTorus Finset
open scoped Classical
set_option autoImplicit false

variable {d m t s n C : ℕ} {M : Mat d m} {H : Torus t → Ext M → ℂ}

lemma cost_bound (hC : 1 ≤ C) (n : ℕ) :
    eps (16*C*n) ≤ eps (2*n)*eps (C*(4*n)) := by
  simp only [eps,div_mul_div_comm,one_mul,← pow_add]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [← Nat.mul_assoc,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

lemma average_lower (hd : Data H) (hs : Spectrum M H) (hC : 1 ≤ C)
    {E : TorusPair d → Prop} {γ : TorusPair d → Z t} {q : TorusPair d → Ext M × Ext M}
    (hE : MeasurableSet {a | E a}) (hγ : Measurable γ)
    (h₁ : ∀ a, (q a).1.base = a 0) (h₂ : ∀ a, (q a).2.base = a 1)
    (hl : ∀ a, E a → eps (2*n) ≤ spec M H (q a) (γ a))
    {W : Finset (Z t)} (hw : eps (C*(4*n)) ≤ (steps 2 d).real {a | E a ∧ γ a ∈ W})
    (j : Torus s →+ Torus t) (hj : Measurable j) (hkill : kills W j) :
    eps (16*C*n) ≤ ∫ p, avgS M H j p ∂(Ext.μ M).prod (Ext.μ M) := by
  have hm : MeasurableSet {a | E a ∧ γ a ∈ W} := hE.inter (hγ W.measurableSet)
  apply (cost_bound hC n).trans
  apply le_trans (mul_le_mul_of_nonneg_left hw (by unfold eps; positivity))
  exact qa_set_lower (hd.avgS_integrable hj) (hs.avgS_nonneg hj) h₁ h₂ hm
    (fun a ha => (hl a ha.1).trans (hs.average j hj (q a) (γ a) (hkill _ ha.2)))

theorem rank_statement : RankStatement := by
  obtain ⟨C,hC,h⟩ := statement
  refine ⟨16*C,by omega,?_⟩
  intro d m t n M H hd hn hs he
  obtain ⟨E,γ,q,hE,hγ,hfin,hq,h₁,h₂,hv,hl⟩ :=
    select_lifts hn M (spec M H) hd.spec_meas hs.nonneg
      (fun a => (hs.joint a).1) (fun a => (hs.joint a).2) he
  have hf := hd.selected_integral (n := n) hq hE hγ hv hl
  obtain ⟨W,hr,hw⟩ := h (n := 4*n) (by omega) M H q hd.meas hd.sum hd.bound
    hq h₁ h₂ E γ hE hγ hfin hf
  refine ⟨W,hr.trans_eq (by ring),?_⟩
  intro s j hj hkill
  have hlower := average_lower hd hs hC hE hγ h₁ h₂ hl hw j hj hkill
  exact ⟨hlower,hlower.trans_eq (hd.avgS_eq_moment hj)⟩

#print axioms average_lower
#print axioms rank_statement

end Cyclic.Sharp.Fibre
