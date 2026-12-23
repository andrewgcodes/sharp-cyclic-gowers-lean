import OrdersCoordFiniteSwap

/-! Order an axis by moving it past the earlier coordinates. Stability
on the next layer makes this interchange exact for the cocycle.
Descending through the layers then gives vanishing everywhere. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower.Rigidity
open Finset
open scoped Classical
set_option autoImplicit false
variable {d n : ℕ} {G H : Model d} {f : Vec d → Vec d → ℝ}

namespace Cocycle
variable (hf : Cocycle G f)
include hf

lemma swap_all (h : Stable G f (n+1)) (i : Fin d) (hi : n ≤ G.w i)
    (s : ℝ) (x : Vec d) : f (axis i s) x = f x (axis i s) := by
  have he (u : Vec d) : G.Agree (n+1) (G.mul u (axis i s)) (G.mul (axis i s) u) :=
    fun j hj => (commute_mod (G.level_mono hi (G.axis_level i s)) u j hj).symm
  apply sub_eq_zero.mp
  change swap f (axis i s) x = 0
  induction x using G.ordered_induction with
  | h0 => rw [swap,(hf.zero _).2,(hf.zero _).1,sub_self]
  | step x j ih => rw [hf.prod_swap h (he _) (he _),ih,hf.swap_axis h i j hi,zero_add]

lemma axis_both (h : Stable G f (n+1)) (i : Fin d) (hi : n ≤ G.w i) (s : ℝ) :
    Both f (axis i s) := by
  intro x
  let a := cut x i.val
  let b := x - a
  have hl (j : Fin d) (hj : a j ≠ 0) : j < i := by
    by_contra hn
    exact hj (if_neg hn)
  have hr (j : Fin d) (hj : b j ≠ 0) : i ≤ j := by
    by_contra! hn
    exact hj (by rw [show b = x-a from rfl,Pi.sub_apply,show a j = x j from if_pos hn,sub_self])
  have hab (j k : Fin d) (hj : a j ≠ 0) (hk : b k ≠ 0) : j ≤ k :=
    (hl j hj).le.trans (hr k hk)
  have hai (j k : Fin d) (hj : a j ≠ 0) (hk : axis i s k ≠ 0) : j ≤ k := by
    rw [axis_support hk]
    exact (hl j hj).le
  have he : G.mul a b = x := (G.ordered _ _ hab).trans (add_sub_cancel _ _)
  have h1 : f (axis i s) a = 0 := (hf.swap_all h i hi s a).trans (hf.ordered a _ hai)
  have h2 : f (G.mul (axis i s) a) b = 0 := by
    rw [hf.right h (commute_mod (G.level_mono hi (G.axis_level i s)) a) b,G.ordered a _ hai]
    apply hf.ordered
    intro j k hj hk
    by_cases hja : a j = 0
    · rw [Pi.add_apply,hja,zero_add] at hj
      rw [axis_support hj]
      exact hr _ hk
    exact hab j k hja hk
  have h3 := hf.assoc (axis i s) a b
  rw [he,h1,h2,hf.ordered a b hab,zero_add,zero_add] at h3
  exact ⟨h3.symm,(hf.swap_all h i hi s _).symm.trans h3.symm⟩

lemma down (h : Stable G f (n+1)) : Stable G f n := by
  intro x hx
  suffices ∀ j : ℕ, j ≤ d → Both f (cut x j) by
    simpa only [cut_full] using this d le_rfl
  intro j hj
  induction j with
  | zero => rw [cut_zero]; exact hf.zero
  | succ j ih =>
    let i : Fin d := ⟨j,hj⟩
    change Both f (cut x (i.val+1))
    rw [G.cut_succ]
    apply Both.mul hf (ih (by omega))
    rcases le_or_gt n (G.w i) with hi|hi
    · exact hf.axis_both h i hi _
    rw [hx i hi,show axis i 0 = 0 by ext; simp [axis]]
    exact hf.zero

theorem vanish (x y : Vec d) : f x y = 0 := by
  have ht : Stable G f (G.step+1) := by
    intro u hu
    rw [G.level_end hu]
    exact hf.zero
  have h : Stable G f 1 :=
    Nat.decreasingInduction (motive := fun n _ => Stable G f n)
      (fun _ _ ih => hf.down ih) ht (by omega)
  exact (h x (G.level_one x) y).1

#print axioms swap_all
#print axioms axis_both
#print axioms vanish
end Cocycle
end Cyclic.Orders.Nil.Lower.Rigidity
