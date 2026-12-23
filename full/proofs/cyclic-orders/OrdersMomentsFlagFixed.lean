import OrdersMomentsFlagTaper
import OrdersFlagDefs

/-! For fixed edges the prescribed integer differences agree on all
nonzero-mask points, including the taper regions of the patches. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Patch
open CenterGuard Gowers
variable {p m r n : ℕ} {U : Fin m → ZMod p} {B : ℝ}
  {h : X p r} {y : Fin r → Vec m} {j : Word r → ZMod p → ℝ}

def changeAt (U : Fin m → ZMod p) (h : X p r) (y : Fin r → Vec m)
    (x : ZMod p) (w : Word r) (i : Fin m) :=
  tuple U x i + (∑ l ∈ w, y l i) - tuple U (vertex h x w) i

lemma change_bound (hy : ∀ l, ‖y l‖ ≤ (2:ℝ)^n)
    (x : ZMod p) (w : Word r) (i : Fin m) :
    |changeAt U h y x w i| ≤ (2:ℝ)^(r+1+n) := by
  have ht (z : ZMod p) : |tuple U z i| ≤ 1/2 := center_bound _
  have hs : |∑ l ∈ w, y l i| ≤ (r:ℝ)*2^n := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (s := w) fun l _ => (Coord.abs_coord_le _ i).trans (hy l)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using card_le_univ w))
      (by positivity)
  have hb : (r:ℝ)+1 ≤ 2^(r+1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := r+1)).le
  have hp : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  rw [changeAt,pow_add]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (ht _) hs))
    (ht _)).trans (by linarith only [hp,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2:ℝ)^n)]))

variable [NeZero p]

lemma change_integer (hy : ∀ l, Nil.integral (y l - tuple U (h l)))
    (x : ZMod p) (w : Word r) (i : Fin m) : ∃ a : ℤ, changeAt U h y x w i = a := by
  induction w using Finset.induction_on with
  | empty => exact ⟨0,by simp [changeAt,vertex]⟩
  | @insert a w ha ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨u,hu⟩ := hy a i
    obtain ⟨v,hv⟩ := affine U (vertex h x w) (h a) i
    have he : vertex h x (insert a w) = vertex h x w + h a := by
      rw [vertex,vertex,sum_insert ha]
      abel
    refine ⟨z+u+v,?_⟩
    rw [changeAt,sum_insert ha,he,Int.cast_add,Int.cast_add,← hz,← hu,← hv]
    simp only [changeAt,Pi.sub_apply,Pi.add_apply]
    abel

lemma change_constant (hj : ∀ w, Patch U B (j w))
    (hy : ∀ l, Nil.integral (y l - tuple U (h l))) {x z : ZMod p}
    (hx : ∀ w, j w (vertex h x w) ≠ 0) (hz : ∀ w, j w (vertex h z w) ≠ 0)
    (w : Word r) (i : Fin m) : changeAt U h y x w i = changeAt U h y z w i := by
  have hb := (hj ∅).diameter (hx ∅) (hz ∅) i
  have hv := (hj w).diameter (hx w) (hz w) i
  simp only [vertex,sum_empty,add_zero] at hb
  have he : |changeAt U h y x w i - changeAt U h y z w i| < 1 := by
    have h₁ := abs_le.mp hb
    have h₂ := abs_le.mp hv
    rw [changeAt,changeAt,abs_lt]
    constructor <;> linarith
  obtain ⟨a,ha⟩ := change_integer hy x w i
  obtain ⟨b,hb⟩ := change_integer hy z w i
  rw [ha,hb] at he ⊢
  by_contra hne
  have hn : a-b ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg Int.cast h))
  exact he.not_ge (by exact_mod_cast Int.one_le_abs hn)

theorem fixed (hj : ∀ w, Patch U B (j w))
    (hy : ∀ l, Nil.integral (y l - tuple U (h l))) (hb : ∀ l, ‖y l‖ ≤ (2:ℝ)^n)
    {x : ZMod p} (hx : ∀ w, j w (vertex h x w) ≠ 0) :
    ∃ D : Word r → Sharp.Z m,
      D ∅ = 0 ∧ (∀ w i, (D w i).natAbs ≤ 2^(r+1+n)) ∧
      ∀ z, (∀ w, j w (vertex h z w) ≠ 0) → ∀ w i,
        (D w i:ℝ) = tuple U z i + (∑ l ∈ w, y l i) - tuple U (vertex h z w) i := by
  choose D hD using change_integer hy x
  refine ⟨D,?_,?_,?_⟩
  · funext i
    have h₁ := hD ∅ i
    simpa [changeAt,vertex] using h₁.symm
  · intro w i
    have ht := change_bound (U := U) (h := h) hb x w i
    rw [hD] at ht
    exact_mod_cast (show ((D w i).natAbs:ℝ) ≤ 2^(r+1+n) by simpa using ht)
  · exact fun z hz w i => (hD w i).symm.trans (change_constant hj hy hx hz w i)

#print axioms change_constant
#print axioms fixed
end Patch
end Cyclic.Orders.Flag
end
