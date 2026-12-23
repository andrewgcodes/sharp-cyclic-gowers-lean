import OrdersNetworkNearStar
import OrdersPartnersMin

/-! Optimize the average of all vertex divergences on a prescribed
event. The star entropy inequality makes the scaled cost coercive.
The support-face variational bound applies to every dominated law. -/
noncomputable section
namespace Cyclic.Orders.Near
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {H : Type} [AddCommGroup H]
namespace Basis

def weight (d : ℕ) : ℝ := 2 * Fintype.card (Word d) / ((d:ℝ)+1)

lemma weight_pos (d : ℕ) : 0 < weight d := by
  have hc : 0 < Fintype.card (Word d) := Fintype.card_pos
  unfold weight
  positivity

variable [Fintype H]

def objective (ν : Law (Params d H)) :=
  potential (slot (H := H) (d := d)) (fun _ : Unit => fun _ => ()) (weight d) 0 ν

lemma objective_eq (ν : Law (Params d H)) :
    objective ν = weight d * ν.KL (Law.unif _) - ∑ w, deficit ν w := by
  simp only [objective,potential,zero_mul,add_zero,deficit]

lemma lower (ν : Law (Params d H)) :
    weight d * ν.KL (Law.unif _) ≤ 2 * objective ν := by
  have hs : 2 * (∑ w, deficit ν w) ≤ weight d * ν.KL (Law.unif _) := by
    rw [weight,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)]
    linarith only [all_cost ν]
  rw [objective_eq]
  linarith only [hs]

lemma upper (ρ : Law (Params d H)) :
    objective ρ ≤ weight d * ρ.KL (Law.unif _) := by
  rw [objective_eq]
  exact sub_le_self _ (sum_nonneg fun _ _ => divAt_nonneg (sublaw_unif ρ) _)

lemma divergence (ν ρ : Law (Params d H)) (h : objective ν ≤ objective ρ)
    (hρ : ρ.KL (Law.unif _) ≤ (n:ℝ)) :
    ν.KL (Law.unif _) ≤ 2 * n := by
  have hm := (h.trans (upper ρ)).trans (mul_le_mul_of_nonneg_left hρ (weight_pos d).le)
  apply le_of_mul_le_mul_left _ (weight_pos d)
  linarith only [hm,lower ν]

lemma form_star {ν : Law (Params d H)}
    (h : ∀ μ, sublaw μ ν → ∑ w, divAt μ ν (slot w) ≤ weight d * μ.KL ν) :
    Star ν slot := by
  intro μ hμ
  have hc : 0 < (Fintype.card (Word d):ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := h μ hμ
  rw [weight,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)] at hs
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc,div_le_iff₀ hc]
  linarith only [hs]

#print axioms lower
#print axioms divergence
#print axioms form_star
end Basis

theorem optimize (d : ℕ) {H : Type} [AddCommGroup H] [Fintype H] {n : ℕ}
    (E : Params d H → Prop) (h : Sharp.eps n ≤ Cube.pr E) :
    ∃ ν : Law (Params d H), Supported ν E ∧ ν.KL (Law.unif _) ≤ 2*n ∧ Star ν slot := by
  have hp : 0 < Cube.pr E := (show 0 < Sharp.eps n by unfold Sharp.eps; positivity).trans_le h
  obtain ⟨ν,hν,hmin,hvar⟩ := minimize (slot (H := H) (d := d))
    (fun _ : Unit => fun _ => ()) (Basis.weight d) 0 E hp
  obtain ⟨ρ,hs,hρ⟩ := supported_unif h
  refine ⟨ν,hν,Basis.divergence ν ρ (hmin ρ hs) hρ,Basis.form_star ?_⟩
  intro μ hμ
  simpa only [zero_mul,add_zero] using hvar μ hμ

#print axioms optimize
end Cyclic.Orders.Near
end
