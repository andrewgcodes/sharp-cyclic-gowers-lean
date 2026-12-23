import OrdersUnitsNearFourMatrix

noncomputable section
namespace Cyclic.Orders.NearFour.Gate.Compiler
open scoped Classical Matrix
set_option autoImplicit false
variable {r s : ℕ}

lemma X_single {j : Letter (r+1) s} (h : 2 ≤ j.wt) :
    X (Pi.single j 1) = 0 := by
  funext i
  cases j <;> simp [Letter.wt,X] at h ⊢

lemma X_single_base {j : Letter (r+1) s} (h : 1 ≤ j.wt) :
    X (Pi.single j 1) 0 = 0 := by
  rw [X_zero]
  cases j <;> simp [Letter.wt] at h ⊢

lemma T_single_base {j : Letter (r+1) s} (h : 2 ≤ j.wt) :
    T (Pi.single j 1) 0 = 0 := by
  rw [T_zero]
  cases j <;> simp [Letter.wt] at h ⊢

namespace Plan
variable (A : Plan r s)

lemma mat_y {j : Letter (r+1) s} (u : Vec (r+1)) (i : Fin s) (h : 2 ≤ j.wt) :
    A.mat u (.y i) j = if .y i = j then 1 else 0 := by
  rw [mat_entry,act,X_single h,inc_zero_arg,add_zero,Pi.single_apply]

lemma mat_last (u : Vec (r+1)) : A.mat u .last .last = 1 := by
  let v : Col r s := Pi.single .last 1
  have hx : X v = 0 := X_single (by simp [Letter.wt])
  have ht : T v = 0 := by funext i; simp [T,v]
  have hl : A.total v = 0 := by simp [total,lin,v,pairs,X]
  rw [mat_entry,act]
  change v .last + _ * (A.total v + A.change u (X v)) + A.change u (T v) = _
  rw [hl,hx,ht,change_zero_arg]
  simp [v]

lemma valid (u : Vec (r+1)) : (shear (r+1) s).Valid 1 (fun _ => A.mat u) := by
  refine ⟨fun _ i j h => ?_,fun _ _ _ _ _ => rfl⟩
  change ¬ Letter.edge i j at h
  cases i with
  | base => simp only [mat_entry,act,Pi.single_apply]
  | x i =>
    cases j <;> simp [Letter.edge,mat_entry,act,Pi.single_apply] at h ⊢
  | pair i k =>
    cases j with
    | x l =>
      simp only [Letter.edge,not_or] at h
      rw [mat_pair_x,if_neg (Ne.symm h.1),if_neg (Ne.symm h.2),zero_add]
      simp
    | _ => simp [Letter.edge,mat_entry,act,Pi.single_apply] at h ⊢
  | y i =>
    apply A.mat_y
    cases j <;> simp [Letter.edge,Letter.wt] at h ⊢
  | last =>
    cases j <;> simp [Letter.edge,A.mat_last] at h ⊢

#print axioms valid
end Plan
end Cyclic.Orders.NearFour.Gate.Compiler
end
