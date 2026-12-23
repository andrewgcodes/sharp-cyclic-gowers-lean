import OrdersResponseDraw

/-! A difference with few presentations is also rare when the
two endpoints are sampled inside the same dense set. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pilot
open Finset Counting
open Cube (pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [Fintype H] [Fintype X] [Nonempty X]
  {n k : ℕ}
def multiple (A : H → Prop) (δ : ℝ) (t : H) :=
  δ ≤ pr (fun c => A c ∧ A (c+t))

def exchange (H : Type) [AddCommGroup H] : H × H ≃ H × H where
  toFun z := (z.1,z.1+z.2)
  invFun z := (z.1,z.2-z.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_left _ _)
  right_inv z := Prod.ext rfl (show z.1+(z.2-z.1) = z.2 by abel)

lemma thin (A : H → Prop) {δ : ℝ} (hδ : 0 ≤ δ) :
    pr (fun z : H × H => A z.1 ∧ A z.2 ∧ ¬ multiple A δ (z.2-z.1)) ≤ δ := by
  rw [← Cube.pr_equiv (exchange H)]
  let P := fun x t => A x ∧ A (x+t) ∧ ¬multiple A δ t
  simp only [exchange,Equiv.coe_fn_mk,add_sub_cancel_left]
  rw [Cube.pr_pair_rev P]
  apply Law.avg_of_le
  intro t _
  by_cases h : multiple A δ t
  · simp only [P,h,not_true_eq_false,and_false]
    simp [Cube.pr,Law.probability,hδ]
  simpa only [P,h,not_false_eq_true,and_true] using (not_le.mp h).le

lemma low {A : H → Prop} [Nonempty (Subtype A)] {δ : ℝ} (hδ : 0 ≤ δ) :
    pr (fun z : Subtype A × Subtype A => ¬ multiple A δ ((z.2:H)-z.1)) * (pr A)^2 ≤ δ := by
  let P := fun z : H × H => A z.1 ∧ A z.2
  let f := fun z : H × H => ¬ multiple A δ (z.2-z.1)
  let q : Subtype A × Subtype A ≃ Subtype P :=
    ⟨fun z => ⟨(z.1,z.2),z.1.property,z.2.property⟩,
      fun z => (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩),fun _ => rfl,fun _ => rfl⟩
  let _ : Nonempty (Subtype P) := ⟨q (Classical.arbitrary _)⟩
  have hs := Response.sub_pr (N:=P) f
  let _ : Fintype (Subtype P) := @Subtype.fintype _ P (fun a => Classical.propDecidable (P a)) _
  have he := Ordered.pr_bij q (fun x : Subtype P => f x)
  refine le_trans (le_of_eq (congrArg₂ (· * ·) he (Response.pr_product A).symm))
    (hs.trans (le_trans (Cube.pr_mono ?_) (thin A hδ)))
  exact fun z h => ⟨h.1.1,h.1.2,h.2⟩

#print axioms low
end Cyclic.Orders.Joint.Pilot
end
