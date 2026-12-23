import OrdersPartnersPotential
import OrdersPartnersVariation

noncomputable section
namespace Cyclic.Orders
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {Ω B C : Type} [Fintype Ω] [Fintype B] [Fintype C]
variable {μ ν : Law Ω}
variable {I J : Type} [Fintype I] [Fintype J]
variable (F : I → Ω → B) (Z : J → Ω → C) (c a : ℝ)

namespace Variation

variable {ρ : Law Ω} {t : ℝ}

lemma sum_line (h : Back μ ν ρ t) (q : Law Ω) :
    (∑ i, divAt ρ q (F i)) - (∑ i, divAt ν q (F i)) =
    (∑ i, divAt ρ ν (F i)) -
      t * ((∑ i, divAt μ q (F i)) - (∑ i, divAt ν q (F i)) - ∑ i, divAt μ ν (F i)) := by
  simp only [← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => (h.map (F i)).KL (q.map (F i))

/-- The exact affine part of the increment is the same for the
objective and for each marginal, with no positive-mass assumption. -/
lemma cost_line (h : Back μ ν ρ t) (q : Law Ω) :
    cost F Z c a ρ q - cost F Z c a ν q = cost F Z c a ρ ν -
      t * (cost F Z c a μ q - cost F Z c a ν q - cost F Z c a μ ν) := by
  unfold cost
  linear_combination c * h.KL q - sum_line F h q + a * sum_line Z h q

lemma cost_le (hs : sublaw μ ν) :
    cost F Z c a μ ν ≤ (|c| + |a| * (Fintype.card J : ℝ)) * μ.KL ν := by
  have hl := μ.KL_nonneg ν hs
  have hF : 0 ≤ ∑ i, divAt μ ν (F i) := sum_nonneg fun i _ => divAt_nonneg hs _
  have hZ : 0 ≤ ∑ j, divAt μ ν (Z j) := sum_nonneg fun j _ => divAt_nonneg hs _
  have hle : (∑ j, divAt μ ν (Z j)) ≤ (Fintype.card J:ℝ)*μ.KL ν := by
    apply (sum_le_sum fun j _ => divAt_le hs (Z j)).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [cost,add_mul,mul_assoc]
  exact add_le_add ((sub_le_self _ hF).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) hl))
    (mul_le_mul (le_abs_self _) hle hZ (abs_nonneg _))

lemma cost_quadratic (hs : sublaw μ ν) (h : Back μ ν ρ t) :
    cost F Z c a ρ ν ≤ t^2 * ((|c| + |a| * (Fintype.card J : ℝ)) * chi μ ν) := by
  apply (cost_le F Z c a (h.sublaw hs)).trans
  exact (mul_le_mul_of_nonneg_left (h.quadratic hs) (by positivity :
    0 ≤ |c| + |a| * (Fintype.card J:ℝ))).trans_eq (by ring)

/-- Nonnegativity on the face follows from a single small step away
from μ. If the relative cost were negative, the positive linear gain
would dominate the quadratic bound. -/
theorem relative_nonneg {E : Ω → Prop} (q : Law Ω) (hν : Supported ν E)
    (hm : ∀ ρ, Supported ρ E → cost F Z c a ν q ≤ cost F Z c a ρ q)
    (hs : sublaw μ ν) : 0 ≤ cost F Z c a μ ν := by
  by_contra! hneg
  let D := (|c| + |a| * (Fintype.card J : ℝ)) * chi μ ν
  have hd : 0 ≤ D := mul_nonneg (by positivity) (chi_nonneg _ _)
  let b := cost F Z c a μ q - cost F Z c a ν q - cost F Z c a μ ν
  have hb : 0 < b := sub_pos.mpr (lt_of_lt_of_le hneg
    (sub_nonneg.mpr (hm μ fun x hx => hν x (hs x hx))))
  obtain ⟨ρ,t,ht,ht',h⟩ := step hs (div_pos hb (show 0 < D+1 by positivity))
  have hp : t*(D+1) ≤ b := (le_div_iff₀ (by positivity)).mp ht'
  have hlt : t^2 * D < t * b := by
    rw [sq,mul_assoc]
    exact mul_lt_mul_of_pos_left (by linarith only [hp,ht]) ht
  have hstep := sub_nonneg.mpr (hm ρ fun x hx => hν x (h.sublaw hs x hx))
  rw [cost_line F Z c a h q] at hstep
  exact (not_lt_of_ge (sub_nonneg.mp hstep)) ((cost_quadratic F Z c a hs h).trans_lt hlt)

#print axioms relative_nonneg
end Variation

theorem minimize [Nonempty Ω] (E : Ω → Prop) (hE : 0 < Cube.pr E) :
    ∃ ν : Law Ω, Supported ν E ∧
      (∀ ρ : Law Ω, Supported ρ E → potential F Z c a ν ≤ potential F Z c a ρ) ∧
      ∀ μ : Law Ω, sublaw μ ν →
        (∑ i, divAt μ ν (F i)) ≤ c * μ.KL ν + a * ∑ j, divAt μ ν (Z j) := by
  obtain ⟨ν,hν,hmin⟩ := potential_min F Z c a E hE
  refine ⟨ν,hν,hmin,?_⟩
  intro μ hs
  have h := Variation.relative_nonneg F Z c a (Law.unif Ω) hν hmin hs
  rw [Variation.cost] at h
  linarith only [h]

#print axioms minimize

end Cyclic.Orders
end
