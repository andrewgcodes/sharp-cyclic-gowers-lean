import OrdersDefs
import GowersOrthogonality

/-! Cauchy--Schwarz on a translate of a group homomorphism. The
translation may be combined with an arbitrary change in the origin of
the freshly sampled parameter. -/
noncomputable section
namespace Cyclic.Orders.Completion
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

open Cube (pr)

variable {X Y : Type} [Fintype X] [Fintype Y] [Fintype H]
section
variable [Nonempty X] [Nonempty Y]

lemma iso (e : X ≃ Y) (P : Y → Prop) : pr (fun x => P (e x)) = pr P := by
  rw [Gowers.pr_expect,Gowers.pr_expect]
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

lemma independent (P : X → Prop) (Q : Y → Prop) :
    pr (fun z : X × Y => P z.1 ∧ Q z.2) = pr P * pr Q := by
  rw [Cube.pr_num,Cube.pr_num,Cube.pr_num,Counting.num_prod,Counting.size_prod,mul_div_mul_comm]

lemma collide (P : X → Y → Prop) :
    (pr (fun z : X × Y => P z.1 z.2))^2 ≤
      pr (fun z : X × Y × Y => P z.1 z.2.1 ∧ P z.1 z.2.2) := by
  rw [Cube.pr_pair P,Cube.pr_pair (fun x (y : Y × Y) => P x y.1 ∧ P x y.2)]
  simp only [independent,← sq]
  exact Law.avg_sq _ _

lemma slide (P : X → H → Prop) (a : X → H) :
    pr (fun z : X × H => P z.1 (a z.1+z.2)) = pr (fun z : X × H => P z.1 z.2) := by
  rw [Cube.pr_pair (fun x t => P x (a x+t)),Cube.pr_pair P]
  simp only [Cube.pr_add]

lemma slide_sub (P : X → H → Prop) (a : X → H) :
    pr (fun z : X × H => P z.1 (z.2-a z.1)) = pr (fun z : X × H => P z.1 z.2) := by
  rw [Cube.pr_pair (fun x t => P x (t-a x)),Cube.pr_pair P]
  simp only [Cube.pr_shift_sub]

end

variable [AddCommGroup X]

theorem translate_sq (P : X → Prop) (v : H →+ X) :
    (pr P)^2 ≤ pr (fun z : X × H => P z.1 ∧ P (z.1+v z.2)) := by
  have ht : pr (fun z : X × H => P (z.1+v z.2)) = pr P := by
    rw [Cube.pr_pair_rev (fun x t => P (x+v t))]
    simp only [Cube.pr_shift,Law.avg_const]
  rw [← ht]
  apply (collide (fun x t => P (x+v t))).trans_eq
  let R := fun x t => P x ∧ P (x+v t)
  have he (a b : H) : pr (fun x => P (x+v a) ∧ P (x+v b)) =
      pr (fun x => R x (b-a)) := by
    rw [← Cube.pr_shift (fun x => R x (b-a)) (v a)]
    simp only [R,map_sub,add_assoc,add_sub_cancel]
  rw [Cube.pr_pair_rev (fun x (z : H × H) => P (x+v z.1) ∧ P (x+v z.2))]
  simp only [he]
  change (Law.unif (H × H)).avg (fun z => pr (fun x => R x (z.2-z.1))) = _
  rw [← Cube.pr_pair_rev (fun x (z : H × H) => R x (z.2-z.1)),
      Cube.pr_pair (fun x (z : H × H) => R x (z.2-z.1)),Cube.pr_pair R]
  apply Law.avg_congr
  intro x _
  rw [Cube.pr_pair (fun a b => R x (b-a))]
  simp only [Cube.pr_shift_sub,Law.avg_const]

theorem slide_sq (P : X → Prop) (v : H →+ X) (Q : X → H → Prop) (a : X → H)
    (h : ∀ x t, P x → P (x+v t) → Q x (a x+t)) :
    (pr P)^2 ≤ pr (fun z : X × H => Q z.1 z.2) := by
  rw [← slide Q a]
  exact (translate_sq P v).trans (Cube.pr_mono fun z hz => h _ _ hz.1 hz.2)

#print axioms collide
#print axioms translate_sq
#print axioms slide_sq

end Cyclic.Orders.Completion
end
