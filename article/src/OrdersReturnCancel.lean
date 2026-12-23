import OrdersReturnBase
import OrdersOrderedPromotion

/-! Return across the distinguished free coordinate. Only the bottom
tag must match. The prefix prototypes survive with the same indices. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Ordered Module
variable {U : Type} [AddCommGroup U] [Module ℚ U]

def changeAt (G : Tab m (r+1) H V) (a b : H) : Tab m r H V :=
  fun p x z => G p x (Fin.cons a z) - G p x (Fin.cons b z)

lemma padTag (n : ℕ) :
    ∃ u : Ordered.Idx (n+n) → Ordered.Idx n, Function.Surjective u := by
  apply decode
  rw [idx_size']
  exact pow_le_pow_right₀ (by norm_num) (by omega)

omit [AddCommGroup H] [Fintype H] [Module ℚ V] in
theorem cancel {G : Tab m (r+1) H V} (hG : E m (r+1) n G) :
    ∃ i : Steps m H → H → Ordered.Idx n, ∀ a b, ∃ F : Tab m r H V,
      E m r (n+n) F ∧ ∀ p, i p a = i p b → F p = changeAt G a b p := by
  induction m with
  | zero =>
    obtain ⟨P,k,h⟩ := E_zero.mp hG
    obtain ⟨Q,hQ⟩ := D_succ.mp h
    choose j hj using hQ
    refine ⟨fun _ => j,fun a b => ?_⟩
    by_cases he : j a = j b
    · refine ⟨changeAt G a b,E_zero.mpr ?_,fun _ _ => rfl⟩
      obtain ⟨u,hu⟩ := padTag n
      choose v hv using hu
      refine ⟨fun t z => P (u t) (Fin.cons a z) - P (u t) (Fin.cons b z),v ∘ k,?_⟩
      have hd := (hj a).sub (hj b)
      rw [he] at hd
      rw [sub_sub_sub_cancel_right] at hd
      apply Eq.mp _ hd
      congr 1
      funext z x
      simp only [Pi.sub_apply,slice,changeAt,Function.comp_apply,hv]
      abel
    · exact ⟨0,E.zero,fun _ hx => (he hx).elim⟩
  | succ m ih =>
    obtain ⟨P,hP⟩ := E_succ.mp hG
    choose k hk using hP
    choose i hi using fun t => ih (hk t)
    refine ⟨fun p => i (p 0) (Fin.tail p),fun a b => ?_⟩
    choose F hF hf using fun t => hi t a b
    let Q := fun t => changeAt (P t) a b
    let D' : Tab (m+1) r H V := fun p => F (p 0) (Fin.tail p) + Q (k (p 0)) (Fin.tail p)
    refine ⟨D',E_succ.mpr ?_,?_⟩
    · obtain ⟨u,hu⟩ := padTag n
      refine ⟨Q ∘ u,fun t => ?_⟩
      obtain ⟨j,hj⟩ := hu (k t)
      refine ⟨j,?_⟩
      have hs : slice D' t = F t + Q (k t) := by
        funext p
        simp only [D',slice,Fin.cons_zero,Fin.tail_cons,Pi.add_apply]
      rw [hs,Function.comp_apply,hj,add_sub_cancel_right]
      exact hF t
    · intro p hp
      unfold D'
      rw [hf _ _ hp]
      funext x z
      simp only [Q,changeAt,Pi.sub_apply,Pi.add_apply,slice,Fin.cons_self_tail]
      abel

def returnCost (m : ℕ) := restrictCost m * 8 + 8

theorem recover (hn : 2 ≤ n) {G : Tab m (r+1) H V} (hG : E m (r+1) n G)
    {T : Tab m r H U} (hT : B m r n T) [FiniteDimensional ℚ U]
    (N : H → U →ₗ[ℚ] V) (S : H → Prop)
    (h : eps n ≤ pr (fun q : Steps m H × H =>
      S q.2 ∧ ∀ x z, G q.1 x (Fin.cons q.2 z) = N q.2 (T q.1 x z))) :
    ∃ J : V →ₗ[ℚ] V, cost J ≤ finrank ℚ U ∧ eps (returnCost m*n) ≤ pr (fun a =>
      S a ∧ E m r (returnCost m*n) (fun p x z => J (N a (T p x z)))) := by
  obtain ⟨i,hi⟩ := cancel hG
  let P := fun p a => S a ∧ ∀ x z, G p x (Fin.cons a z) = N a (T p x z)
  obtain ⟨b,hb⟩ := collide P i h
  obtain ⟨J,hj,hJ⟩ := quotient (N b).range
  refine ⟨J,hj.le.trans (N b).finrank_range_le,?_⟩
  let R := fun a p => P p a ∧ P p b ∧ i p a = i p b
  have hr := many R (by omega : 1 ≤ 2*(n+n)) (hb.trans_eq
    (Completion.iso (Equiv.prodComm H (Steps m H)) _).symm)
  rw [show 2*(2*(n+n)) = 8*n by omega] at hr
  have hcost : returnCost m*n = restrictCost m*(8*n) + 8*n := by
    rw [returnCost,add_mul,mul_assoc]
  refine (eps_le (show 8*n ≤ returnCost m*n by omega)).trans (hr.trans (pr_mono ?_))
  intro a ha
  obtain ⟨_,hp⟩ := pr_exists ((eps_pos _).trans_le ha)
  obtain ⟨F,hF,hf⟩ := hi a b
  refine ⟨hp.1.1,?_⟩
  have hg : B m r (8*n) (fun p x z => J (N a (T p x z))) :=
    ((hT.map (N a)).map J).mono (by omega)
  refine (hg.restricted (by omega) ((hF.map J).mono (by omega)) ?_).mono (by omega)
  apply ha.trans (pr_mono ?_)
  rintro p ⟨⟨_,he⟩,⟨_,he'⟩,eq⟩
  funext x z
  rw [hf p eq,changeAt,he,he',map_sub,hJ _ ⟨_,rfl⟩,sub_zero]

#print axioms cancel
#print axioms recover
end Cyclic.Orders.Return
end
