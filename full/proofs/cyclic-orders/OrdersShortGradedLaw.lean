import OrdersShortGraded

/-! Group operations needed for the graded law. Ordering gives a
factorization into axes and a two-sided inverse without any lattice
assumption on the graded coefficients. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance.Graded
open Finset Sharp.Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {G : Model d}
variable (M : Graded G)

@[simp] lemma id_left (x : Vec d) : M.op 0 x = x :=
  (M.ordered 0 x (by simp)).trans (zero_add x)

@[simp] lemma id_right (x : Vec d) : M.op x 0 = x :=
  (M.ordered x 0 (by simp)).trans (add_zero x)

lemma axis_add (i : Fin d) (s t : ℝ) : M.op (axis i s) (axis i t) = axis i (s+t) := by
  rw [M.ordered _ _ (fun _ _ h k => le_of_eq ((axis_support h).trans (axis_support k).symm))]
  ext j
  by_cases hj : j = i <;> simp [axis,hj]

lemma axis_cancel (i : Fin d) (t : ℝ) : M.op (axis i t) (axis i (-t)) = 0 := by
  rw [M.axis_add,add_neg_cancel]
  ext j
  simp [axis]

lemma cut_next (x : Vec d) (i : Fin d) :
    cut x (i.val+1) = M.op (cut x i.val) (axis i (x i)) := by
  rw [G.cut_succ,M.ordered,G.ordered]
  all_goals
    intro j k hj hk
    rw [axis_support hk]
    by_contra h
    exact hj (if_neg (not_lt.mpr (le_of_not_ge h)))

lemma induction {P : Vec d → Prop} (h0 : P 0)
    (hs : ∀ x i, P (cut x i.val) → P (M.op (cut x i.val) (axis i (x i)))) (x : Vec d) :
    P x := by
  apply G.ordered_induction h0 _ x
  intro y i hy
  rw [← G.cut_succ,M.cut_next]
  exact hs y i hy

lemma inverse_exists (x : Vec d) : ∃ y, M.op x y = 0 ∧ M.op y x = 0 := by
  induction x using M.induction with
  | h0 => exact ⟨0,M.id_left 0,M.id_left 0⟩
  | hs x i ih =>
    obtain ⟨y,hy,hy'⟩ := ih
    refine ⟨M.op (axis i (-x i)) y,?_,?_⟩
    · rw [M.assoc,← M.assoc (axis i _),M.axis_cancel,M.id_left,hy]
    · rw [M.assoc,← M.assoc y,hy',M.id_left,M.axis_add,neg_add_cancel]
      ext j
      simp [axis]

lemma agree {x x' y y' : Vec d} (hx : G.Agree n x x') (hy : G.Agree n y y') :
    G.Agree n (M.op x y) (M.op x' y') := by
  intro i hi
  have h := G.cross_congr (M.law i) (fun j hj => hx j (hj.trans hi))
    (fun j hj => hy j (hj.trans hi))
  simpa only [hx i hi,hy i hi,sub_left_inj] using h

lemma congr_left {x y : Vec d} (h : G.Agree n x y) (z : Vec d) :
    G.Agree n (M.op z x) (M.op z y) :=
  M.agree (fun _ _ => rfl) h

lemma congr_right {x y : Vec d} (h : G.Agree n x y) (z : Vec d) :
    G.Agree n (M.op x z) (M.op y z) :=
  M.agree h (fun _ _ => rfl)

lemma commute_mod {x y : Vec d} {a b : ℕ} (hx : G.level a x) (hy : G.level b y)
    (hn : n ≤ a+b) : G.Agree n (M.op x y) (M.op y x) := by
  intro i hi
  have he := G.cross_vanish (M.law i) hx hy (hi.trans_le hn)
  have he' := G.cross_vanish (M.law i) hy hx (by omega)
  rw [sub_eq_zero.mp he,sub_eq_zero.mp he',add_comm]

lemma right_factor {x y : Vec d} (h : G.Agree n x y) :
    ∃ u, G.level n u ∧ M.op y u = x := by
  obtain ⟨z,h1,h2⟩ := M.inverse_exists y
  have hh := M.congr_left h z
  rw [h2] at hh
  exact ⟨_,hh,by rw [← M.assoc,h1,M.id_left]⟩

lemma left_factor {x y : Vec d} (h : G.Agree n x y) :
    ∃ u, G.level n u ∧ M.op u y = x := by
  obtain ⟨z,h1,h2⟩ := M.inverse_exists y
  have hh := M.congr_right h z
  rw [h1] at hh
  exact ⟨_,hh,by rw [M.assoc,h2,M.id_right]⟩

#print axioms inverse_exists
#print axioms commute_mod
#print axioms right_factor
end Cyclic.Orders.Nil.Balance.Graded
end
