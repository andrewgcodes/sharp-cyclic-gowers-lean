import OrdersGowersFaces
import OrdersGowersCollision

/-! Replace one step at a time by an independent sample while keeping
the opposite face fixed. No division by two takes place in the group. -/
noncomputable section
namespace Cyclic.Orders.Completion
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

open Cube (pr)

def restricted (R : H → Prop) (q : H → V) (s : Word d) (x : Params d H) :=
  face q univ x.1 x.2 = 0 ∧ ∀ w ⊆ s, R (slot w x)

def shiftBase (i : Fin d) : H →+ Params d H :=
  AddMonoidHom.mk' (fun t => (Pi.single i (-t),t)) (by
    intro a b
    rw [neg_add,Pi.single_add]
    rfl)

lemma reflected_zero {q : H → V} {i : Fin d} {h : Fin d → H} {x t : H}
    (hx : face q univ h x = 0)
    (hy : face q univ (h + Pi.single i (-t)) (x+t) = 0) :
    face q univ (Function.update h i t) x = 0 := by
  rw [face_zero_iff q i] at hx hy ⊢
  rw [face_single _ (notMem_erase i _),face_single _ (notMem_erase i _),
    Pi.add_apply,Pi.single_eq_same,show x+t+(h i+ -t) = x+h i by abel] at hy
  have ht (a : H) : face q (univ.erase i) (Function.update h i t) a =
      face q (univ.erase i) h a := by
    apply face_congr
    intro j hj
    exact Function.update_of_ne (mem_erase.mp hj).1 t h
  rw [ht,ht,Function.update_self,hx,hy]

lemma reflected {R : H → Prop} {q : H → V} {s : Word d} {i : Fin d}
    {h : Fin d → H} {x t : H} (hx : restricted R q s (h,x))
    (hy : restricted R q s (h + Pi.single i (-t), x+t)) :
    restricted R q (insert i s) (Function.update h i t,x) := by
  have he (w : Word d) (hw : i ∉ w) (y : H) :
      Gowers.vertex (Function.update h i t) y w = Gowers.vertex h y w :=
    vertex_congr y (fun j hj => Function.update_of_ne (show j ≠ i from fun e => hw (e ▸ hj)) t h)
  constructor
  · exact reflected_zero (q := q) (h := h) (i := i) (x := x) (t := t) hx.1 hy.1
  · intro w hw
    have hs := subset_insert_iff.mp hw
    change R (Gowers.vertex (Function.update h i t) x w)
    by_cases hm : i ∈ w
    · rw [← insert_erase hm,Gowers.vertex_insert _ _ (notMem_erase _ _),Function.update_self,
        he _ (notMem_erase _ _)]
      have eq : Gowers.vertex h (x+t) (w.erase i) =
          Gowers.vertex (h+Pi.single i (-t)) (x+t) (w.erase i) := by
        apply vertex_congr
        intro j hj
        rw [Pi.add_apply,Pi.single_eq_of_ne (mem_erase.mp hj).1,add_zero]
      rw [eq]
      exact hy.2 _ hs
    · rw [he w hm]
      rw [erase_eq_of_notMem hm] at hs
      exact hx.2 _ hs

def swapStep (i : Fin d) (w : Params d H × H) : Params d H × H :=
  ((Function.update w.1.1 i w.2,w.1.2),w.1.1 i)

omit [AddCommGroup H] in
lemma swapStep_inv (i : Fin d) : Function.Involutive (swapStep (H := H) i) := by
  rintro ⟨⟨h,x⟩,t⟩
  simp [swapStep,Function.update_idem]

variable [Fintype H]

lemma reflect_prob (R : H → Prop) (q : H → V) {s : Word d} {i : Fin d} :
    (pr (restricted R q s))^2 ≤ pr (restricted R q (insert i s)) := by
  apply (translate_sq (restricted R q s) (shiftBase i)).trans
  let P := fun z : Params d H × H => restricted R q (insert i s) z.1
  rw [← Cube.pr_pad (restricted R q (insert i s)) H,← Cube.pr_equiv (swapStep_inv i).toPerm P]
  apply Cube.pr_mono
  rintro ⟨⟨h,x⟩,t⟩ ⟨hx,hy⟩
  simp only [shiftBase,AddMonoidHom.mk'_apply,Prod.mk_add_mk] at hy
  exact reflected (h := h) (x := x) (t := t) (i := i) hx hy

lemma restrict_power (R : H → Prop) (q : H → V) (s : Word d) :
    (pr (restricted R q (∅ : Word d)))^(2^s.card) ≤ pr (restricted R q s) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Cube.pr_range _).1 _) ih 2).trans
      (reflect_prob R q (i := i))

end Cyclic.Orders.Completion

namespace Cyclic.Orders
open Finset Completion
set_option autoImplicit false

theorem base_to_all {k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
    (A R : H → Prop) (q : H → V) (h : ∀ x, R x → A x) :
    (Cube.pr (fun x : Params k H => exactCube A q x ∧ R x.2))^(2^k) ≤
      Cube.pr (exactCube (d := k) R q) := by
  have _ := h
  have he : Cube.pr (fun x : Params k H => exactCube A q x ∧ R x.2) ≤
      Cube.pr (restricted R q (∅ : Word k)) := by
    apply Cube.pr_mono
    rintro ⟨h,x⟩ ⟨⟨-,ha⟩,hx⟩
    refine ⟨(face_univ q h x).trans ha,fun w hw => ?_⟩
    rw [subset_empty.mp hw]
    simpa only [slot,Gowers.vertex_empty] using hx
  have ht := restrict_power R q (univ : Word k)
  rw [card_univ,Fintype.card_fin] at ht
  apply ((pow_le_pow_left₀ (Cube.pr_range _).1 he _).trans ht).trans
  apply Cube.pr_mono
  rintro ⟨h,x⟩ ⟨ha,hr⟩
  exact ⟨fun w => hr w (subset_univ _),(face_univ q h x).symm.trans ha⟩

#print axioms base_to_all
end Cyclic.Orders
end
