import OrdersNominationFreeze

/-! Signed sums are taken after correction, so their coefficient
cost is independent of the size of the dilation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open Denom.Exact (IBox ev)
variable {V J : Type} [AddCommGroup V] [Fintype J] {n k d : ℕ}

lemma box_eval (w : J → ℤ) (f : J → V) {U : Fin d → V}
    (hw : cost w ≤ 2^k) (h : ∀ j, w j ≠ 0 → IBox n U (f j)) :
    IBox (k+n) U (eval f w) := by
  have ht (j : J) : ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^n) ∧
      (w j ≠ 0 → f j = ev U z) := by
    by_cases hj : w j = 0
    · exact ⟨0,by simp,fun hh => (hh hj).elim⟩
    obtain ⟨z,hz,he⟩ := h j hj
    exact ⟨z,hz,fun _ => he⟩
  choose z hz he using ht
  refine ⟨eval z w,?_,?_⟩
  · intro i
    rw [eval,Finset.sum_apply,pow_add]
    apply (Int.natAbs_sum_le ..).trans
    apply le_trans _ (Nat.mul_le_mul_right _ hw)
    rw [cost,sum_mul]
    apply sum_le_sum
    intro j _
    rw [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hz j i)
  rw [eval_eq (g:=fun j => ev U (z j)) w he]
  have hm := eval_map (NearFour.Anchor.read U).toAddMonoidHom z w
  simpa only [LinearMap.toAddMonoidHom_coe,NearFour.Anchor.read_apply,ev] using hm

lemma box_neg {U : Fin d → V} {x} (hx : IBox n U x) : IBox n U (-x) := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨-z,fun i => by simpa using hz i,?_⟩
  simp [ev]

lemma box_add {U : Fin d → V} {x y} (hx : IBox n U x) (hy : IBox n U y) :
    IBox (n+1) U (x+y) := by
  simpa only [sub_neg_eq_add] using hx.sub (box_neg hy)

lemma eval_component {L : Type} (e : J → L → V) (w : J → ℤ) (i : L) :
    eval (fun j => e j i) w = eval e w i := by simp only [eval,Finset.sum_apply,Pi.smul_apply]

#print axioms box_eval
end Cyclic.Orders.Joint.Menu
end
