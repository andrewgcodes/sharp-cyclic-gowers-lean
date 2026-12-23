import OrdersCoefficientsBoolean
import OrdersPartnersNearBinary
import OrdersPeel

/-! On a star-contracting law a positive escape event has fixed mass.
The constant does not depend on the size or exponent of either group. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Near
open scoped Classical BigOperators
set_option autoImplicit false

variable {Ω H V : Type} [Fintype Ω] [Fintype H] [AddCommGroup V]
variable {k d : ℕ} {ν : Law Ω} {X : Word d → Ω → H}

lemma pay_any (h : Star ν X) (hd : 4*2^k ≤ d) (P : H → Prop)
    (hsupp : ∀ x, 0 < ν.mass x → (∃ i, P (X i x)) → eps k ≤ Cube.pr (fun w => P (X w x)))
    (he : ∃ x, 0 < ν.mass x ∧ ∃ i, P (X i x)) :
    eps (d+1) ≤ ν.probability (fun x => ∃ w, P (X w x)) := by
  let E := fun x => ∃ w, P (X w x)
  let p := ν.probability E
  obtain ⟨x,hx,hE⟩ := he
  have hp : 0 < p := ν.prob_pos E hx hE
  let μ := ν.given E
  have hs : sublaw μ ν := fun _ hx => (ν.given_support E hp hx).2
  have ha : eps k ≤ 𝔼 w, μ.probability (fun x => P (X w x)) := by
    rw [avg_probability]
    exact μ.le_avg fun y hy => hsupp y (hs y hy) (ν.given_support E hp hy).1
  have ht : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hp.le (ν.probability_le_one E))
  have hw : ∀ w, ν.probability (fun x => P (X w x)) ≤ Real.exp (- -Real.log p) := by
    intro w
    rw [neg_neg,Real.exp_log hp]
    exact ν.probability_mono fun _ h => ⟨w,h⟩
  have hb := star_events h hs (fun _ => P) hw
  have heq : μ.KL ν = -Real.log p := ν.given_KL E hp
  rw [heq] at hb
  have h4 : 4 ≤ ((d:ℝ)+1) * eps k := by
    rw [eps,mul_one_div,le_div_iff₀ (by positivity)]
    have hcast : (4:ℝ)*2^k ≤ d := by exact_mod_cast hd
    linarith only [hcast]
  have hl : 4 * (-Real.log p) ≤ 2 * (-Real.log p) + ((d:ℝ)+1) * Real.log 2 := by
    apply (mul_le_mul_of_nonneg_right h4 ht).trans
    rw [mul_assoc,mul_comm (eps k)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha ht) (by positivity)).trans hb
  apply (Real.log_le_log_iff (eps_pos (d+1)) hp).mp
  rw [eps,one_div,Real.log_inv,Real.log_pow,Nat.cast_add,Nat.cast_one]
  linarith only [hl,ht]

lemma pay_vertex (h : Star ν X) (hd : 4*2^k ≤ d) (P : H → Prop)
    (hsupp : ∀ x, 0 < ν.mass x → (∃ i, P (X i x)) → eps k ≤ Cube.pr (fun w => P (X w x)))
    (he : ∃ z, 0 < (ν.prod (Law.unif (Word d))).mass z ∧ P (X z.2 z.1)) :
    eps (k+(d+1)) ≤ (ν.prod (Law.unif (Word d))).probability (fun z => P (X z.2 z.1)) := by
  have hn : ∃ x, 0 < ν.mass x ∧ ∃ i, P (X i x) := by
    obtain ⟨⟨x,i⟩,hx,hi⟩ := he
    rw [Law.prod_mass] at hx
    exact ⟨x,pos_of_mul_pos_left hx (Law.nn _ _),i,hi⟩
  have hpay := pay_any h hd P hsupp hn
  rw [show eps (k+(d+1)) = eps k * eps (d+1) by rw [eps,eps,eps,pow_add,div_mul_div_comm,one_mul]]
  apply (mul_le_mul_of_nonneg_left hpay (eps_pos k).le).trans
  rw [Law.probability,← Law.avg_smul,Law.probability,Law.avg_prod]
  apply ν.avg_mono
  intro x hx
  split
  · rename_i hyes
    rw [mul_one]
    exact hsupp x hx hyes
  · rw [mul_zero]
    exact (Cube.pr_range (fun w => P (X w x))).1

lemma pay_multiple (h : Star ν X) (hd : 4*2^k ≤ d) (q : H → V)
    (hl : ∀ x, 0 < ν.mass x → low (k+1) (fun w => q (X w x))) (t : ℕ)
    (he : ∃ z, 0 < (ν.prod (Law.unif (Word d))).mass z ∧ t • q (X z.2 z.1) ≠ 0) :
    eps (k+(d+1)) ≤
      (ν.prod (Law.unif (Word d))).probability (fun z => t • q (X z.2 z.1) ≠ 0) := by
  refine pay_vertex h hd (fun y => t • q y ≠ 0) ?_ he
  intro x hx hne
  refine boolean_support ?_ hne
  obtain ⟨c,hc,hc'⟩ := hl x hx
  refine ⟨fun s => t • c s,fun s hs => by simp only [hc s hs,smul_zero],fun s => ?_⟩
  change t • q (X s x) = _
  simp only at hc'
  rw [hc' s,smul_sum]

#print axioms pay_multiple
end Cyclic.Orders.Coefficients
end
