import OrdersPartnersKL

noncomputable section
namespace Cyclic.Orders
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false

variable {Ω H : Type} [Fintype Ω] [Fintype H]
variable {μ ν : Law Ω} {X U : Ω → H} {t : ℝ}

/-- A single Gibbs test suffices, including events of probability zero. -/
theorem KL_event (h : sublaw μ ν) (A : Ω → Prop)
    (hA : ν.probability A ≤ Real.exp (-t)) :
    t * μ.probability A ≤ μ.KL ν + 1 := by
  let f := fun x => if A x then Real.exp t else 1
  have hlog : μ.avg (fun x => Real.log (f x)) = t * μ.probability A := by
    rw [Law.probability,← Law.avg_smul]
    apply μ.avg_congr
    intro x _
    by_cases h : A x <;> simp [f,h]
  have hle : ν.avg f ≤ 1 + Real.exp t * ν.probability A := by
    rw [Law.probability,← Law.avg_smul,← ν.avg_const 1,← ν.avg_add]
    apply ν.avg_mono
    intro x _
    by_cases h : A x <;> simp [f,h]
  have hmul := mul_le_mul_of_nonneg_left hA (Real.exp_pos t).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hmul
  have hg := μ.gibbs ν h f (fun x => by unfold f; split <;> positivity)
  linarith

variable [Nonempty H]

lemma uniform_pair : Law.unif (H × H) = (Law.unif H).prod (Law.unif H) := by
  ext ⟨a,b⟩
  rw [Law.prod_mass]
  simp [Law.unif,Fintype.card_prod]

/-- Replacing the uniform first factor by the actual marginal subtracts
precisely its divergence. -/
theorem KL_marginal_uniform (ν : Law Ω) (X U : Ω → H) :
    (ν.map (fun x => (X x,U x))).KL ((ν.map X).prod (Law.unif H)) =
    (ν.map (fun x => (X x,U x))).KL (Law.unif (H × H)) -
      (ν.map X).KL (Law.unif H) := by
  rw [uniform_pair]
  simp only [Law.KL,Law.H,Law.avg_map]
  simp only [← Law.avg_sub]
  apply ν.avg_congr
  intro x hx
  rw [Law.prod_mass,Law.prod_mass,Real.log_mul (ν.mass_map_pos X hx).ne'
    (Law.unif_positive _).ne',Real.log_mul (Law.unif_positive _).ne' (Law.unif_positive _).ne']
  ring

variable [Nonempty Ω]

theorem transfer_prod
    (hxu : (Law.unif Ω).map (fun x => (X x,U x)) = Law.unif (H × H))
    (E : H → H → Prop) (ht : 0 < t)
    (hE : ((ν.map X).prod (Law.unif H)).probability (fun z => E z.2 z.1) ≤ Real.exp (-t)) :
    ν.probability (fun x => E (U x) (X x)) ≤ (ν.KL (Law.unif Ω) + 1) / t := by
  let Y := fun x => (X x,U x)
  have had : sublaw (ν.map Y) ((ν.map X).prod (Law.unif H)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (ν.map_support Y _).mp hy
    rw [show Y x = (X x,U x) from rfl,Law.prod_mass]
    exact mul_pos (ν.mass_map_pos X hx) (Law.unif_positive _)
  have hco := divAt_le (sublaw_unif ν) Y
  rw [divAt,hxu] at hco
  have hkl : (ν.map Y).KL ((ν.map X).prod (Law.unif H)) ≤ ν.KL (Law.unif Ω) := by
    rw [KL_marginal_uniform]
    exact (sub_le_self _ ((ν.map X).KL_nonneg _ (sublaw_unif _))).trans hco
  have he := KL_event had (fun z => E z.2 z.1) hE
  rw [le_div_iff₀ ht,mul_comm]
  simpa only [Law.probability,Law.avg_map,Y] using! he.trans (add_le_add_left hkl 1)

theorem transfer
    (hxu : (Law.unif Ω).map (fun x => (X x,U x)) = Law.unif (H × H))
    (E : H → H → Prop) (ht : 0 < t)
    (hE : ∀ u, ν.probability (fun x => E u (X x)) ≤ Real.exp (-t)) :
    ν.probability (fun x => E (U x) (X x)) ≤ (ν.KL (Law.unif Ω) + 1) / t := by
  apply transfer_prod hxu E ht
  rw [Law.probability,Law.avg_prod,Law.avg_map,Law.avg_swap]
  exact (Law.unif H).avg_of_le (fun u _ => hE u)

#print axioms KL_event
#print axioms KL_marginal_uniform
#print axioms transfer

end Cyclic.Orders
end
