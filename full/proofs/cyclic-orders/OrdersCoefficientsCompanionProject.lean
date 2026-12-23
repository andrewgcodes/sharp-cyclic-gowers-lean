import OrdersCoefficientsCompanionRows
import OrdersReturnCompanion

/-! Projection of a coarse integral model to an exact model modulo a
fixed space of dimension at most d. There is no rank charge for the
length of the coarse model in the final application of simultaneous rank. -/
noncomputable section
namespace Cyclic.Orders.Companion.Height
open Finset Matrix Denom.Exact Module
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {k L d r j : ℕ}

theorem project (A : H → Prop) (q : H → V) (E : Params k H → Prop)
    (U : Fin r → V) (P : Fin d → V)
    (hq : ∀ x, A x → IBox L U (q x))
    (hE : ∀ x, E x → Coefficients.event A q (IBox L P) x) :
    ∃ (v : H → Fin (r+d) → ℤ)
      (Y : (Fin (r+d) → ℚ) →ₗ[ℚ] V)
      (D : Submodule ℚ (Fin (r+d) → ℚ)), finrank ℚ D ≤ d ∧
      (∀ x, A x → q x = Y (Short.rat (v x))) ∧
      (∀ x, A x → ∀ i, (v x i).natAbs ≤ 2^(outSize (rowSize k r d L))) ∧
      ∀ x, E x → alt (fun w => Short.rat (v (slot w x))) ∈ D := by
  unfold IBox at hq
  choose! c hc he using hq
  let u := fun x => Fin.append (c x) (0 : Fin d → ℤ)
  let M := Fintype.linearCombination ℚ (Fin.append U P)
  have hu (x) (hx : A x) : ∀ i, (u x i).natAbs ≤ 2^L :=
    append_bound (hc x hx) (fun i => by simp)
  have hm (x) (hx : A x) : M (Short.rat (u x)) = q x :=
    (ev_left U P (c x)).trans (he x hx).symm
  have rel (p : Subtype E) : IBox L P (alt (fun w => q (slot w p.val))) :=
    (hE _ p.property).2
  unfold IBox at rel
  choose z hz hez using rel
  let rows := fun p : Subtype E => alt (fun w => u (slot w p.val)) -
    Fin.append (0 : Fin r → ℤ) (z p)
  have heq (p : Subtype E) : Short.rat (rows p) =
      alt (fun w => Short.rat (u (slot w p.val))) - includeRight r d (Short.rat (z p)) := by
    change liftInt _ (_ - _) = _
    rw [map_sub]
    exact congrArg₂ (· - ·) (rat_alt _) (include_rat _ _)
  have hrows (p : Subtype E) (i) : (rows p i).natAbs ≤ 2^(rowSize k r d L) :=
    row_le _ (fun w => hu _ ((hE _ p.property).1 w)) _ (hz p) i
  have hzero (p : Subtype E) : M (Short.rat (rows p)) = 0 := by
    rw [heq,map_sub,← include_rat]
    have h (w) := hm _ ((hE _ p.property).1 w)
    change M (alt _) - Fintype.linearCombination ℚ (Fin.append U P) _ = 0
    rw [ev_right,← hez p]
    simp only [alt,map_sum,map_zsmul,h,sub_self]
  obtain ⟨p⟩ := Short.exists_pivot rows hrows
  obtain ⟨Y,hy⟩ := p.factor M hzero
  let π := Denom.act p.proj
  let T := π.comp (includeRight r d)
  let v := fun x => p.proj *ᵥ (u x)
  have hv (x) : π (Short.rat (u x)) = Short.rat (v x) := Denom.act_rat _ _
  refine ⟨v,Y,T.range,?_,?_,?_,?_⟩
  · exact T.finrank_range_le.trans (by rw [Module.finrank_pi,Fintype.card_fin])
  · intro x hx
    rw [← hv,← hm x hx,hy]
    rfl
  · intro x hx
    exact projected_le (by unfold rowSize; omega) (by unfold rowSize; omega)
      (by unfold rowSize; omega) p (hu x hx)
  intro x hx
  refine ⟨Short.rat (z ⟨x,hx⟩),?_⟩
  have hk : π (Short.rat (rows ⟨x,hx⟩)) = 0 := by
    unfold π
    rw [Denom.act_rat,p.proj_kills]
    funext i
    simp [Short.rat]
  rw [heq,map_sub,sub_eq_zero] at hk
  simp only [alt,map_sum,map_zsmul,hv] at hk
  exact hk.symm

#print axioms project
end Cyclic.Orders.Companion.Height
end
