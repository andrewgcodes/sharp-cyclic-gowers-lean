import OrdersDefs
import CoordLift

/-! Lifting additive cubes through a Freiman map and evaluating
integer monomials of degree less than the cube dimension. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open Coord (BoolPoly affine)
open scoped BigOperators
set_option autoImplicit false
variable {k t m : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

/-- A Freiman map on the vertex set preserves the whole affine cube,
even when distinct Boolean vertices have the same image. -/
theorem freiman_slot (A : H → Prop) (u : H → V)
    (hu : ∀ x y z w, A x → A y → A z → A w → x+y=z+w → u x+u y=u z+u w)
    (c : Params k H) (hc : inside A c) (s : Word k) :
    u (slot s c) = affine (u c.2) (fun i => u (slot {i} c) - u c.2) s := by
  induction s using Finset.induction_on with
  | empty => simp [slot,Gowers.vertex,affine]
  | @insert i s hi ih =>
    have eq : slot (insert i s) c + slot ∅ c = slot s c + slot {i} c := by
      simp only [slot,Gowers.vertex,sum_insert hi,sum_empty,sum_singleton]
      abel
    have h := hu _ _ _ _ (hc _) (hc _) (hc _) (hc _) eq
    rw [show slot ∅ c = c.2 by simp [slot,Gowers.vertex],ih] at h
    unfold affine at h ⊢
    rw [sum_insert hi]
    rw [eq_sub_of_add_eq h]
    abel

private lemma linear_product {ι : Type} (f : ι → Word k → ℝ)
    (hf : ∀ i, BoolPoly 1 (f i)) (s : Finset ι) :
    BoolPoly s.card (fun w => ∏ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,card_empty] using
      (Coord.BoolPoly.const (a:=k) (k:=0) 1)
  | @insert i s hi ih =>
    simp only [card_insert_of_notMem hi,prod_insert hi]
    rw [Nat.add_comm]
    exact (hf i).mul ih

theorem monomial_exact (A : H → Prop) (u : Fin t → H → ℤ)
    (hu : ∀ i x y z w, A x → A y → A z → A w → x+y=z+w →
      u i x + u i y = u i z + u i w) (c : Params k H) (hc : inside A c) (ht : t < k) :
    alt (fun w => ∏ i, u i (slot w c)) = 0 := by
  let f (i : Fin t) (w : Word k) := (u i (slot w c) : ℝ)
  have hl (i : Fin t) : BoolPoly 1 (f i) := by
    have hfi : f i = fun w =>
        ((affine (u i c.2) (fun j => u i (slot {j} c) - u i c.2) w : ℤ) : ℝ) :=
      funext fun w => congrArg (fun z : ℤ => (z : ℝ)) (freiman_slot A (u i) (hu i) c hc w)
    rw [hfi]
    exact Coord.BoolPoly.affine_poly _ _
  have hp : BoolPoly t (fun w => ∏ i, f i w) := by
    simpa only [card_univ,Fintype.card_fin] using linear_product f hl univ
  have hv := hp.alternating ht
  simp only [pow_add,mul_assoc,← mul_sum] at hv
  have he := (mul_eq_zero.mp hv).resolve_left (by norm_num)
  apply Int.cast_injective (α := ℝ)
  simpa only [alt,zsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_prod,
    Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_zero,f] using he

theorem internal_exact (A : H → Prop) (u : H → Fin t → Fin m → ℤ)
    (q : H → (Fin t → Fin m) → ℤ)
    (hu : ∀ x y z w, A x → A y → A z → A w → x+y=z+w → u x+u y=u z+u w)
    (hq : ∀ x, A x → ∀ i, q x i = ∏ j, u x j (i j))
    (c : Params (t+1) H) (hc : inside A c) :
    alt (fun w => q (slot w c)) = 0 := by
  funext i
  have he := monomial_exact A (fun j x => u x j (i j))
    (fun j x y z w hx hy hz hw h => congrFun (congrFun (hu x y z w hx hy hz hw h) j) (i j))
    c hc (Nat.lt_succ_self t)
  simp only [alt,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,fun w => hq _ (hc w) i]
  exact he

#print axioms freiman_slot
#print axioms monomial_exact
#print axioms internal_exact
end Cyclic.Orders.Companion
end
