import OrdersNetworkPotential
import OrdersPartnersMin

/-! Entropic pair selection for separated Boolean words.
Both the contraction exponent and the divergence budget depend only on
the number of cube directions. The underlying group may have even order. -/

noncomputable section
namespace Cyclic.Orders
open Sharp Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace Charge
variable {I : Type} [Fintype I] {d m n : ℕ}
open Root (Index sign)
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {μ ν : Law (Params d H)}

def exponent (d : ℕ) : ℝ := slots (Index d) / (2 * slots (Index d) - 1/40)

lemma slots_pos (hd : 10 ≤ d+1) : 1 ≤ slots (Index d) := by
  unfold slots
  nlinarith only [index_size hd]

lemma exponent_bounds (hd : 10 ≤ d+1) : 1/2 < exponent d ∧ exponent d < 1 := by
  have h := slots_pos hd
  have hp : 0 < 2 * slots (Index d) - 1/40 := by linarith
  rw [exponent,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

lemma contract_of_cost (hd : 10 ≤ d+1) (h : sublaw μ ν) (hc : 0 ≤ cost μ ν)
    {u v : Word d} (ha : apart u v) :
    exponent d * (divAt μ ν (slot u) + divAt μ ν (slot v)) ≤ μ.KL ν := by
  have hp : 0 < 2 * slots (Index d) - 1/40 := by linarith only [slots_pos hd]
  rw [exponent,div_mul_eq_mul_div,div_le_iff₀ hp]
  have he := dual hd h ha
  rw [gap] at he
  rw [cost_eq] at hc
  linarith only [he,hc]

lemma budget (hd : 10 ≤ d+1) (ν ρ : Law (Params d H))
    (h : cost ν (Law.unif _) ≤ cost ρ (Law.unif _)) (hρ : ρ.KL (Law.unif _) ≤ (n:ℝ)) :
    ν.KL (Law.unif _) ≤ ((80*(d+1)^2 : ℕ):ℝ)*n := by
  have hc := (cost_lower hd ν).trans (h.trans (cost_upper hd (sublaw_unif ρ)))
  have ht := hc.trans (mul_le_mul_of_nonneg_left hρ (zero_le_one.trans (slots_pos hd)))
  have he : ((80*(d+1)^2 : ℕ):ℝ) = 40 * slots (Index d) := by
    rw [slots,size,Fintype.card_fin]
    push_cast
    ring
  rw [he]
  linarith only [ht]

theorem select (hd : 10 ≤ d+1) (w : Fin m → Word d) (hw : spread w)
    (E : Params d H → Prop) (he : eps n ≤ Cube.pr E) :
    ∃ ν : Law (Params d H), Supported ν E ∧
      ν.KL (Law.unif _) ≤ ((80*(d+1)^2 : ℕ):ℝ)*n ∧
      Contract ν (fun i => slot (w i)) (exponent d) := by
  have hp : 0 < eps n := by unfold eps; positivity
  obtain ⟨ν,hν,hmin,hvar⟩ :=
    minimize (edgeMap (d := d)) (faceMap (d := d)) (coeff (Index d)) (price (Index d))
      E (hp.trans_le he)
  obtain ⟨ρ,hs,hρ⟩ := supported_unif he
  refine ⟨ν,hν,budget hd ν ρ (hmin ρ hs) hρ,?_⟩
  intro μ h i j hij
  apply contract_of_cost hd h _ (hw i j hij)
  rw [cost,Variation.cost]
  linarith only [hvar μ h]

#print axioms select
end Charge

theorem optimize (d m : ℕ) (hd : 10 ≤ d+1) (w : Fin m → Word d) (hw : spread w) :
    ∃ (α : ℝ) (C : ℕ), 1/2 < α ∧ α < 1 ∧ 1 ≤ C ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {H : Type} [AddCommGroup H] [Fintype H]
        (E : Params d H → Prop), eps n ≤ Cube.pr E →
        ∃ ν : Law (Params d H), Supported ν E ∧ ν.KL (Law.unif _) ≤ (C:ℝ)*n ∧
          Contract ν (fun i => slot (w i)) α := by
  obtain ⟨h₁,h₂⟩ := Charge.exponent_bounds hd
  refine ⟨Charge.exponent d,80*(d+1)^2,h₁,h₂,Nat.succ_le_of_lt (by positivity),?_⟩
  intro n _ H _ _ E hE
  exact Charge.select hd w hw E hE

#print axioms optimize
end Cyclic.Orders
end
