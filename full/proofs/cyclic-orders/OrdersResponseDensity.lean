import OrdersResponseDefs

/-! A completion in one direction costs at most a fourth power
of density, uniformly in the already completed directions. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
variable {H Y : Type} [AddCommGroup H] [Fintype H] [Fintype Y] [Nonempty Y]

def complete (D : H → Prop) (q : Point H) :=
  ∀ x ∈ ({q.1,q.2.1+q.2.2-q.1,q.2.1,q.2.2} : Finset H), D x

lemma pr_product (D : H → Prop) : pr (fun x : H × H => D x.1 ∧ D x.2) = pr D ^ 2 := by
  rw [Cube.pr_pair (fun a b => D a ∧ D b)]
  have h (a : H) : pr (fun b => D a ∧ D b) = (if D a then 1 else 0) * pr D := by
    by_cases ha : D a
    · simp [ha]
    simp [ha,Cube.pr,Law.probability]
  simp_rw [h]
  rw [Law.avg_mul, sq]
  rfl

def sums (H : Type) [AddCommGroup H] : H × H ≃ H × H where
  toFun z := (z.2,z.1-z.2)
  invFun z := (z.1+z.2,z.1)
  left_inv z := Prod.ext (show z.2+(z.1-z.2) = z.1 by abel) rfl
  right_inv z := Prod.ext rfl (show z.1+z.2-z.1 = z.2 by abel)

def completion (H : Type) [AddCommGroup H] : Point H ≃ Point H where
  toFun z := (z.2.1+z.2.2,z.1,z.2.1)
  invFun z := (z.2.1,z.2.2,z.1-z.2.2)
  left_inv z := Prod.ext rfl (Prod.ext rfl (show z.2.1+z.2.2-z.2.1=z.2.2 by abel))
  right_inv z := Prod.ext (show z.2.2+(z.1-z.2.2)=z.1 by abel) rfl

theorem completion_density (D : H → Prop) : pr D ^ 4 ≤ pr (complete D) := by
  let A := fun s t : H => D t ∧ D (s-t)
  have he : pr D ^ 2 = (Law.unif H).avg fun s => pr (A s) := by
    rw [← pr_product,← Cube.pr_equiv (sums H)]
    exact Cube.pr_pair A
  rw [show 4=2*2 from rfl,pow_mul,he]
  apply ((Law.unif H).avg_sq _).trans
  have he' : (Law.unif H).avg (fun s => pr (A s)^2) =
      pr (fun z : Point H => A z.1 z.2.1 ∧ A z.1 z.2.2) := by
    simp_rw [← pr_product]
    exact (Cube.pr_pair (fun s (z:H×H) => A s z.1 ∧ A s z.2)).symm
  rw [he',← Cube.pr_equiv (completion H)]
  apply Cube.pr_mono
  rintro ⟨t,c,d⟩ ⟨⟨ht,hu⟩,hc,hd⟩
  change D t at ht
  change D (c+d-t) at hu
  change D c at hc
  change D (c+d-c) at hd
  rw [add_sub_cancel_left] at hd
  simp [complete,ht,hu,hc,hd]

theorem slices (D : Y → H → Prop) :
    pr (fun z : Y × H => D z.1 z.2)^4 ≤
      pr (fun z : Y × Point H => complete (D z.1) z.2) := by
  rw [Cube.pr_pair D,Cube.pr_pair (fun y => complete (D y))]
  rw [show 4=2*2 from rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) ((Law.unif Y).avg_sq _) 2).trans
  apply ((Law.unif Y).avg_sq _).trans
  refine Law.avg_mono _ fun y _ => ?_
  rw [← pow_mul]
  exact completion_density _

#print axioms completion_density
#print axioms slices
end Cyclic.Orders.Joint.Response
end
