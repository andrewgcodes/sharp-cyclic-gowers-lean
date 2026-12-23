import OrdersReturnCancel
import OrdersOrderedMetricErr

/-! Return from matching on the transposed table. Only one frozen
matrix must be paid for. Arbitrary readouts act on the exact old table,
so no bound on their action on metric residuals is required. -/
noncomputable section
namespace Cyclic.Orders.Return.Metric
open Finset Sharp Ordered Coefficients
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k L d t : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

variable {U : Type} [AddCommGroup U] [Module ℚ U]

omit [Module ℚ V] in
theorem exact_restricted (C : Balls V) (hn : 1 ≤ n) {F G : Tab m r H V}
    (hF : B m r n F) (hG : E m r n G)
    (h : eps n ≤ pr (fun p => ∀ x z, C.near n (F p x z - G p x z))) :
    Err m r (restrictCost m*n) (C.near (restrictCost m*n)) F := by
  induction m generalizing n with
  | zero =>
    obtain ⟨p,hp⟩ := Cube.pr_exists ((eps_pos _).trans_le h)
    rw [restrictCost]
    refine ⟨G,hG.mono (by omega),fun q x z => C.mono (by omega : n ≤ 10*n) ?_⟩
    rw [Subsingleton.elim q p]
    exact hp x z
  | succ m ih =>
    obtain ⟨P,hp⟩ := E_succ.mp hG
    choose k hk using hp
    rw [← pr_cons] at h
    obtain ⟨a,ha⟩ := collide_tag k hn h
    let j := (8*restrictCost m+8)*n
    have hj : j = restrictCost m*(8*n)+8*n := by unfold j; ring
    rw [restrictCost,mul_assoc]
    obtain ⟨_,Q,_,hq⟩ := B_succ.mp (hF.mono (by omega : n ≤ j))
    have b := err_bounds (H := H) C m r
    refine err_succ.mpr (b.atomAt (l := j) (by omega) (slice F) Q ?_ (slice F a) ?_)
    · intro t u
      obtain ⟨i,hi⟩ := hq t u
      exact ⟨i,Err.of_exact hi (C.zero _)⟩
    refine (eps_le (by omega : 8*n ≤ j)).trans (ha.trans (pr_mono ?_))
    intro t ht
    have hg := (hk t).sub (hk a)
    rw [ht.1,sub_sub_sub_cancel_right] at hg
    refine b.mono (ih (by omega : 1 ≤ 8*n)
      (((hF.slice t).sub (hF.slice a)).mono (by omega)) (hg.mono (by omega)) ?_) (by omega)
    apply ht.2.trans (pr_mono ?_)
    intro p hz x z
    simp only [slice,Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact C.mono (by omega : n+n ≤ 8*n) (C.minus (hz.1 x z) (hz.2 x z))

theorem recover (hn : 2 ≤ n) {Q : V → Prop} {G : Tab m (r+1) H V}
    (hG : Err m (r+1) n Q G) {T : Tab m r H U} (hT : B m r n T)
    (M : H → U →ₗ[ℚ] V) (S : H → Prop)
    (h : eps n ≤ pr (fun q : Steps m H × H =>
      S q.2 ∧ ∀ x z, G q.1 x (Fin.cons q.2 z) = M q.2 (T q.1 x z))) :
    ∃ b, S b ∧ ∀ C : Balls V, (∀ v, Q v → C.near n v) →
      (∀ p x z, C.near n (M b (T p x z))) →
      eps (returnCost m*n) ≤ pr (fun a => S a ∧
        Err m r (returnCost m*n) (C.near (returnCost m*n))
          (fun p x z => M a (T p x z))) := by
  obtain ⟨g,hg,hq⟩ := hG
  obtain ⟨i,hi⟩ := cancel hg
  let P := fun p a => S a ∧ ∀ x z, G p x (Fin.cons a z) = M a (T p x z)
  obtain ⟨b,hb⟩ := collide P i h
  let R := fun a p => P p a ∧ P p b ∧ i p a = i p b
  obtain ⟨_,_,h₀,_⟩ := Cube.pr_exists ((eps_pos _).trans_le hb)
  refine ⟨b,h₀.1,?_⟩
  intro C he hM
  have hr := many R (by omega : 1 ≤ 2*(n+n)) (hb.trans_eq
    (Completion.iso (Equiv.prodComm H (Steps m H)) _).symm)
  rw [show 2*(2*(n+n)) = 8*n by omega] at hr
  have hcost : returnCost m*n = restrictCost m*(8*n) + 8*n := by
    rw [returnCost,add_mul,mul_assoc]
  refine (eps_le (show 8*n ≤ returnCost m*n by omega)).trans (hr.trans (pr_mono ?_))
  intro a ha
  obtain ⟨_,hp⟩ := Cube.pr_exists ((eps_pos _).trans_le ha)
  obtain ⟨F,hF,hf⟩ := hi a b
  refine ⟨hp.1.1,(err_bounds C _ _).mono (exact_restricted C (by omega : 1 ≤ 8*n)
    ((hT.map (M a)).mono (by omega)) (hF.mono (by omega)) ?_) (by omega)⟩
  apply ha.trans (pr_mono ?_)
  rintro p ⟨⟨_,ea⟩,⟨_,eb⟩,eq⟩ x z
  have hx := he _ (hq p x (Fin.cons a z))
  have hy := he _ (hq p x (Fin.cons b z))
  rw [ea] at hx
  rw [eb] at hy
  refine C.mono (by omega : n+n+n ≤ 8*n) ?_
  rw [hf p eq,changeAt]
  convert C.triangle (C.minus hx hy) (hM p x z) using 1
  abel

#print axioms exact_restricted
#print axioms recover
end Cyclic.Orders.Return.Metric
end
