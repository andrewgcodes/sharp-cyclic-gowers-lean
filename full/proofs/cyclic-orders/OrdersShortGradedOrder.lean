import OrdersShortGradedSwap

/-! Commuting one axis into its ordered position. The surrounding
prefix cancels by stability one level higher. The full layer then
follows by successive multiplication of its coordinate axes. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance.Graded
open Finset Sharp.Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {G : Model d}
variable {M : Graded G} {F : Vec d →ₗ[ℝ] ℝ}

lemma Stable.axis_commute (h : M.Stable F (n+1)) (i : Fin d) (hi : n ≤ G.w i)
    (s : ℝ) (hz : ∀ j t, M.swap F (axis i s) (axis j t) = 0) (x : Vec d) :
    M.swap F (axis i s) x = 0 := by
  have he (u : Vec d) : G.Agree (n+1) (M.op u (axis i s)) (M.op (axis i s) u) :=
    M.commute_mod (G.level_one _) (G.axis_level i _) (by omega)
  induction x using M.induction with
  | h0 => simp [swap]
  | hs y j ih => rw [h.prod_swap (he _) (he _),ih,hz,zero_add]

lemma insert_ordered (M : Graded G) (x : Vec d) (i : Fin d) (s : ℝ) :
    M.op (cut x i.val) (M.op (axis i s) (x-cut x i.val)) = x + axis i s := by
  have hi (k : Fin d) (hk : (x-cut x i.val) k ≠ 0) : i ≤ k := by
    by_contra! hn
    exact hk (by rw [Pi.sub_apply,show cut x i.val k = x k from if_pos hn,sub_self])
  have hj : M.op (axis i s) (x-cut x i.val) = axis i s + (x-cut x i.val) := by
    apply M.ordered
    intro k l hk hl
    rw [axis_support hk]
    exact hi _ hl
  rw [hj,M.ordered]
  · abel
  intro k l hk hl
  have hki : k < i := by
    by_contra hn
    exact hk (if_neg hn)
  by_contra! hkl
  have hli := hkl.trans hki
  exact hl (by rw [Pi.add_apply,show axis i s l = 0 from if_neg hli.ne,zero_add,
    Pi.sub_apply,show cut x i.val l = x l from if_pos hli,sub_self])

lemma split_ordered (M : Graded G) (x : Vec d) (i : Fin d) :
    M.op (cut x i.val) (x-cut x i.val) = x := by
  rw [M.ordered,add_sub_cancel]
  intro j k hj hk
  have hji : j < i := lt_of_not_ge (fun h => hj (if_neg (not_lt.mpr h)))
  have hik : i ≤ k := le_of_not_gt fun h =>
    hk (by rw [Pi.sub_apply,show cut x i.val k = x k from if_pos h,sub_self])
  exact hji.le.trans hik

lemma Stable.axis_stable (h : M.Stable F (n+1)) (i : Fin d) (hi : n ≤ G.w i)
    (s : ℝ) (hz : ∀ j t, M.swap F (axis i s) (axis j t) = 0) (x : Vec d) :
    F (M.op (axis i s) x) = F (axis i s) + F x ∧
      F (M.op x (axis i s)) = F x + F (axis i s) := by
  have hc := h.axis_commute i hi s hz
  let b := x - cut x i.val
  have hm : G.Agree (n+1) (M.op (axis i s) b) (M.op b (axis i s)) :=
    M.commute_mod (G.axis_level i _) (G.level_one _) (by omega)
  have he := h.left hm (cut x i.val)
  rw [show F (M.op (axis i s) b) - F (M.op b (axis i s)) = 0 from hc b] at he
  unfold b at he
  rw [M.insert_ordered,← M.assoc (cut x i.val) (x-cut x i.val),M.split_ordered,map_add] at he
  have hv := (sub_eq_zero.mp he).symm
  exact ⟨(sub_eq_zero.mp (hc x)).trans (hv.trans (add_comm _ _)),hv⟩

def Both (M : Graded G) (F : Vec d →ₗ[ℝ] ℝ) (z : Vec d) :=
  ∀ x, F (M.op z x) = F z + F x ∧ F (M.op x z) = F x + F z

lemma both_zero : M.Both F 0 := by intro x; simp

lemma Both.mul {x y : Vec d} (hx : M.Both F x) (hy : M.Both F y) :
    M.Both F (M.op x y) := by
  intro z
  constructor
  · rw [M.assoc,(hx _).1,(hy _).1,(hx _).1,add_assoc]
  · rw [← M.assoc,(hy _).2,(hx _).2,(hy _).2,add_assoc]

lemma stable_of_axes (h : ∀ i : Fin d, n ≤ G.w i → ∀ s, M.Both F (axis i s)) :
    M.Stable F n := by
  intro x y hx
  suffices ∀ m : ℕ, m ≤ d → M.Both F (cut x m) by
    simpa only [cut_full] using this d le_rfl y
  intro m hm
  induction m with
  | zero => rw [cut_zero]; exact both_zero
  | succ m ih =>
    let i : Fin d := ⟨m,hm⟩
    change M.Both F (cut x (i.val+1))
    rw [M.cut_next]
    refine (ih (by omega)).mul ?_
    rcases le_or_gt n (G.w i) with hle|hlt
    · exact h i hle _
    rw [hx i hlt,show axis i 0 = 0 by ext; simp [axis]]
    exact both_zero

#print axioms Stable.axis_stable
#print axioms stable_of_axes
end Cyclic.Orders.Nil.Balance.Graded
end
