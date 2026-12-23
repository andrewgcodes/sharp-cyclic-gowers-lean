import SharpControlUnimodular

/-! Extend a unimodular map within just the designated weight layer.
The distinguished generator is placed first in that layer so that
decreasing its weight later will preserve the ordering. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
set_option autoImplicit false
variable {d k : ℕ} {G : Model d}

namespace Layer
variable (G : Model d) (k : ℕ) (E : Vec (count G k) ≃ₗ[ℝ] Vec (count G k))

def act : Vec d →ₗ[ℝ] Vec d :=
  LinearMap.id - (lift G k).comp (part G k) +
    (lift G k).comp (E.toLinearMap.comp (part G k))

lemma act_apply (x : Vec d) : act G k E x =
    x - lift G k (part G k x) + lift G k (E (part G k x)) := rfl

lemma act_part (x : Vec d) : part G k (act G k E x) = E (part G k x) := by
  rw [act_apply,map_add,map_sub,part_lift,part_lift,sub_self,zero_add]

lemma act_inv (x : Vec d) : act G k E.symm (act G k E x) = x := by
  rw [act_apply G k E.symm,act_part,E.symm_apply_apply,act_apply,add_sub_cancel_right,
    sub_add_cancel]

def change : Vec d ≃ₗ[ℝ] Vec d :=
  LinearEquiv.ofLinearMap (act G k E) (act G k E.symm) (LinearMap.ext (act_inv G k E.symm))
    (LinearMap.ext (act_inv G k E))

lemma act_off (x : Vec d) (i : Fin d) (hi : G.w i ≠ k) : act G k E x i = x i := by
  rw [act_apply,Pi.add_apply,Pi.sub_apply,lift_off G _ hi,lift_off G _ hi,sub_zero,add_zero]

lemma act_axis (i : Fin d) (hi : G.w i ≠ k) : act G k E (axis i 1) = axis i 1 := by
  have he : part G k (axis i 1) = 0 := by
    funext j
    rw [part_apply,axis,if_neg]
    · rfl
    intro he
    exact hi (he ▸ (place G k j).property)
  rw [act_apply,he,map_zero,map_zero,map_zero,sub_zero,add_zero]

lemma act_block (hint : ∀ x, integral x → integral (E x)) : Block G (act G k E) := by
  constructor
  · intro x hx
    have hp := integral_part G k hx
    exact integral_sum (hx.sub (integral_lift G k hp)) (integral_lift G k (hint _ hp))
  intro i j he
  by_cases hi : G.w i = k
  · rw [act_off G k E _ j (by omega)]
    exact if_neg (ne_of_apply_ne G.w he)
  rw [act_axis G k E i hi]
  all_goals exact if_neg (ne_of_apply_ne G.w he)
end Layer

structure Adapted (L : Test G) where
  frame : Frame G
  i : Fin d
  weight : G.w i = L.k
  first : ∀ j, G.w j = L.k → i ≤ j
  fixed : ∀ j, G.w j ≠ L.k → frame.col j = axis j 1
  c : ℤ
  ne : c ≠ 0
  paired : ∀ x, pairing L.l (frame.B x) = c * x i

theorem Test.adapted (L : Test G) : Nonempty (Adapted L) := by
  let S := Finset.univ.filter fun i => G.w i = L.k
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp L.ne
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      by_contra e
      exact hi (L.support i e)⟩⟩
  let i := S.min' hs
  have hi : G.w i = L.k := (Finset.mem_filter.mp (S.min'_mem hs)).2
  let j := (place G L.k).symm ⟨i,hi⟩
  obtain ⟨E,c,hc,hint,hpair⟩ := isolate _ (L.part_ne rfl) j
  let F : Frame G :=
    ⟨Layer.change G L.k E,Layer.act_block G L.k E fun x => (hint x).mpr,
      Layer.act_block G L.k E.symm fun x hx => (hint _).mp (by rwa [E.apply_symm_apply])⟩
  refine ⟨F,i,hi,fun b hb => Finset.min'_le S b (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hb⟩),Layer.act_axis G L.k E,c,hc,fun x => ?_⟩
  rw [L.pairing_part rfl]
  change pairing _ (part G L.k (Layer.act G L.k E x)) = _
  rw [Layer.act_part,hpair,part_apply]
  simp [j]

#print axioms Test.adapted
end Cyclic.Sharp.Balance
