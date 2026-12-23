import OrdersGowersAgreementPeel

/-! Every exact cube supplies an exact derivative cube by exposing its
first direction. Sample the remaining directions uniformly. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Start
open Finset Completion Sharp
open Cube (pr pr_mono pr_pair pr_pair_rev pr_subtract pr_range)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {H : Type} [AddCommGroup H]

def edge (q : H → ℝ) (M : H → Finset (H → ℝ)) (x y : H) :=
  covered (fun z => q (z+(y-x))-q z) (M (y-x)) x

def marked (P : Params (d+1) H → Prop) (E : H → H → Prop) (z : Params (d+1) H) :=
  P z ∧ E z.2 (z.2 + z.1 0)

lemma derive {A : H → Prop} {q : H → ℝ} {h : Fin d → H} {x u : H}
    (hz : exactCube A q (Fin.cons u h,x)) :
    exactCube (fun _ => True) (fun y => q (y+u)-q y) (h,x) := by
  have he := (face_univ q (Fin.cons u h) x).trans hz.2
  have hu : (univ : Word (d+1)) = insert 0 (raised (univ : Word d)) := by
    rw [Fin.univ_succ,cons_eq_insert]
    rfl
  rw [hu,face_insert _ (show (0 : Fin (d+1)) ∉ raised (univ : Word d) from
    Gowers.zero_notMem_succ _),Fin.cons_zero,raised_face,raised_face,sub_eq_zero] at he
  refine ⟨fun _ => trivial,?_⟩
  rw [← face_univ (fun y => q (y+u)-q y) h x]
  have hs (w : Word d) : Gowers.vertex h x w + u = Gowers.vertex h (x+u) w := by
    unfold Gowers.vertex
    abel
  simp only [face,hs,variation_sub]
  exact sub_eq_zero.mpr he.symm

variable [Fintype H]

lemma mark {A : H → Prop} {q : H → ℝ} (M : H → Finset (H → ℝ))
    (hM : ∀ u, pr (fun z : Params d H =>
      exactCube (fun _ => True) (fun x => q (x+u)-q x) z ∧
      ¬covered (fun x => q (x+u)-q x) (M u) z.2) ≤ eps (n+1))
    (h : eps n ≤ pr (exactCube (d:=d+1) A q)) :
    eps (n+1) ≤ pr (marked (exactCube (d:=d+1) A q) (edge q M)) := by
  have hmiss : pr (fun z : Params (d+1) H =>
      exactCube A q z ∧ ¬ edge q M z.2 (z.2 + z.1 0)) ≤ eps (n+1) := by
    let e : H × Params d H ≃ Params (d+1) H :=
      (Equiv.prodAssoc ..).symm.trans (Equiv.prodCongr (Fin.consEquiv (fun _ => H)) (Equiv.refl H))
    rw [← iso e]
    change pr (fun z : H × Params d H => exactCube A q (Fin.cons z.1 z.2.1,z.2.2) ∧
      ¬ edge q M z.2.2 (z.2.2 + (Fin.cons z.1 z.2.1 : Fin (d+1) → H) 0)) ≤ _
    simp only [Fin.cons_zero,edge,add_sub_cancel_left]
    rw [pr_pair (fun u (z : Params d H) => exactCube A q (Fin.cons u z.1,z.2) ∧
      ¬covered (fun x => q (x+u)-q x) (M u) z.2)]
    apply Law.avg_of_le
    intro u _
    exact (pr_mono (fun _ hz => ⟨derive hz.1,hz.2⟩)).trans (hM u)
  exact le_trans (by rw [eps,eps,pow_succ,← div_div]; linarith :
    eps (n+1) ≤ eps n - eps (n+1)) (pr_subtract h hmiss)

#print axioms mark
end Cyclic.Orders.Agreement.Start
end
