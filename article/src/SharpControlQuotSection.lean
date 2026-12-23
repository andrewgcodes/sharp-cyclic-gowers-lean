import SharpControlQuotBasis

/-! Assemble the passive right inverse. First match the horizontal
coordinates. The remaining discrepancy is the displayed value of an
element in the horizontal kernel, hence can be lifted vertically. -/
noncomputable section
namespace Cyclic.Sharp.Transfer.QuotChart
open Coord Sparse Finset
set_option autoImplicit false
variable {d r : ℕ} {ι κ : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {G : Model d} {τ : ι} {C : ι → Matrix κ κ ℚ}
  (S : QuotChart G r τ C)

theorem representatives (X : κ → Vec d) (Z : ι → Vec d)
    (hX : ∀ j, RatVec (X j)) (hZ : ∀ i, RatVec (Z i))
    (ha : ∀ j, S.a (X j) = 0)
    (hx : ∀ g, S.a g = 0 → (∑ j, S.x g j • S.x (X j)) = S.x g)
    (hz : ∀ i, G.level 2 (Z i))
    (hv : ∀ g, S.a g = 0 → S.x g = 0 → (∑ i, S.v g i • S.v (Z i)) = S.v g) :
    S.Representatives := by
  let p := fun g => combo X (S.x g)
  let u := fun g => S.v g - S.v (p g)
  let q := fun g => combo Z (u g)
  have hp (j) : Generated S.x S.v (fun g => p g j) :=
    Generated.combo hX (fun k => Generated.horizontal k) j
  have hu (i) : Generated S.x S.v (fun g => u g i) :=
    (Generated.central i).sub ((S.v_deg i).generate hp)
  have hq (j) : Generated S.x S.v (fun g => q g j) := Generated.combo hZ hu j
  refine ⟨fun g => G.mul (p g) (q g),Generated.product hp hq G,fun g hg => ?_⟩
  have hpa : S.a (p g) = 0 := by
    ext i
    simpa only [ha,Pi.zero_apply,mul_zero,sum_const_zero] using (S.a_deg i).combo X (S.x g)
  have hpx : S.x (p g) = S.x g := by
    ext j
    have he := congrFun (hx g hg) j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    exact ((S.x_deg j).combo X (S.x g)).trans he
  let c := G.mul (G.inv (p g)) g
  have hc : G.mul (p g) c = g := G.mul_inv_cancel _ _
  have ham (a b) : S.a (G.mul a b) = S.a a + S.a b :=
    funext fun j => (S.a_deg j).horizontal le_rfl _ _
  have hxm (a b) : S.x (G.mul a b) = S.x a + S.x b :=
    funext fun j => (S.x_deg j).horizontal le_rfl _ _
  have hca : S.a c = 0 := by
    have h := ham (p g) c
    rw [hc,hg,hpa,zero_add] at h
    exact h.symm
  have hcx : S.x c = 0 := by
    have h := hxm (p g) c
    rw [hc,hpx] at h
    exact (add_eq_left.mp h.symm)
  have hcv : u g = S.v c := by
    ext i
    have he := S.passive _ _ hpa hca i
    rw [hc,hcx] at he
    simp only [rationalBil,Pi.zero_apply,mul_zero,sum_const_zero,add_zero] at he
    change S.v g i - S.v (p g) i = S.v c i
    rw [he,add_sub_cancel_left]
  obtain ⟨hql,hqv⟩ := S.vertical_sum hz (u g)
  have hqv' : S.v (q g) = u g := hqv.trans (by rw [hcv,hv c hca hcx])
  obtain ⟨hqa,hqx⟩ := S.on_vertical hql
  refine ⟨by rw [ham,hpa,zero_add];exact hqa,by rw [hxm,hpx];exact add_eq_left.mpr hqx,?_⟩
  ext i
  rw [S.passive _ _ hpa hqa i,hqv']
  simp only [hqx,rationalBil,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,u,Pi.sub_apply,
    add_sub_cancel]

lemma reps_of_units [DecidableEq κ] (X : κ → Vec d) (Z : ι → Vec d)
    (hX : ∀ j, RatVec (X j)) (hZ : ∀ i, RatVec (Z i))
    (ha : ∀ j, S.a (X j) = 0) (hx : ∀ i j, S.x (X i) j = if j = i then 1 else 0)
    (hz : ∀ i, G.level 2 (Z i)) (hv : ∀ i j, S.v (Z i) j = if j = i then 1 else 0) :
    S.Representatives := by
  apply S.representatives X Z hX hZ ha _ hz
  · intro g _ _
    funext j
    simp [Finset.sum_apply,hv,mul_ite]
  intro g _
  funext j
  simp [Finset.sum_apply,hx,mul_ite]

#print axioms representatives
#print axioms reps_of_units
end Cyclic.Sharp.Transfer.QuotChart
