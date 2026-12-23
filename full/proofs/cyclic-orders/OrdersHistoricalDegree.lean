import OrdersResponsePrepare

/-! The original chart domain is kept intact for constructing
the star words. Only the triples at which responses are requested
need high degree in all three historical directions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {n : ℕ}

def DenseAt (n : ℕ) (E : Point H → Prop) (z : Point H) :=
  eps n ≤ pr (fun a => E (a,z.2.1,z.2.2)) ∧
  eps n ≤ pr (fun b => E (z.1,b,z.2.2)) ∧
  eps n ≤ pr (fun c => E (z.1,z.2.1,c))

theorem weak (E : Point H → Prop) (e : ((H × H) × H) ≃ Point H) (k : ℕ) :
    pr (fun z => E z ∧ ¬ eps k ≤ pr (fun a => E (e ((e.symm z).1,a)))) ≤ eps k := by
  let D := fun y a => E (e (y,a))
  rw [← Ordered.pr_bij e]
  simp only [Equiv.symm_apply_apply]
  rw [Cube.pr_pair (fun y a => D y a ∧ ¬ eps k ≤ pr (D y))]
  apply Law.avg_of_le
  intro y _
  by_cases h : eps k ≤ pr (D y)
  · simp only [h,not_true_eq_false,and_false]
    simp [pr,Law.probability,(eps_pos k).le]
  simpa only [h,not_false_eq_true,and_true] using (not_le.mp h).le

theorem degree (E : Point H → Prop) (he : eps n ≤ pr E) :
    eps (n+1) ≤ pr (fun z => E z ∧ DenseAt (n+3) E z) := by
  have h₁ := weak E (first H) (n+3)
  have h₂ := weak E (second H) (n+3)
  have h₃ := weak E (third H) (n+3)
  let P := fun z : Point H => eps (n+3) ≤ pr (fun a => E (a,z.2.1,z.2.2))
  let Q := fun z : Point H => eps (n+3) ≤ pr (fun b => E (z.1,b,z.2.2))
  let R := fun z : Point H => eps (n+3) ≤ pr (fun c => E (z.1,z.2.1,c))
  have e₁ := Cube.pr_subtract (Q:=P) he h₁
  have e₂ := Cube.pr_subtract (Q:=Q) e₁
    ((Cube.pr_mono (fun z hz => ⟨hz.1.1,hz.2⟩)).trans h₂)
  have e₃ := Cube.pr_subtract (Q:=R) e₂
    ((Cube.pr_mono (fun z hz => ⟨hz.1.1.1,hz.2⟩)).trans h₃)
  refine le_trans ?_ (e₃.trans (Cube.pr_mono (fun z h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩)))
  rw [Ordered.eps_add',Ordered.eps_add',show eps 1 = 1/2 by norm_num [eps],
    show eps 3 = 1/8 by norm_num [eps]]
  linarith [eps_pos n]

#print axioms degree
end Cyclic.Orders.Joint.Response
end
