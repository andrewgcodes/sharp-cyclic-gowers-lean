import OrdersBracketPaths

/-! Matrix multiplication reads a path from left to right. Summing
its terminal entry over profiles returns exactly one tensor term. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

namespace Blocks
open Tensor
variable {k : ℕ}

def edge (G : Model d) (n : ℕ) (u : Factors d) (f : Profile k) (x : Fin d) : Mat n :=
  Matrix.of fun i j =>
    if j.val = i.val+1 ∧ wt f i.val + G.w x = wt f j.val then
      u i.val (letter x)
    else 0

theorem edge_apply (G : Model d) (n : ℕ) (u : Factors d) (f : Profile k) (x : Fin d) (i j : Row n) :
    edge G n u f x i j =
      if j.val = i.val+1 ∧ wt f i.val + G.w x = wt f j.val then
        u i.val (letter x)
      else 0 := rfl

theorem edge_support (G : Model d) (n : ℕ) (u : Factors d) (f : Profile k) (x : Fin d)
    (i j : Row n) (h : edge G n u f x i j ≠ 0) :
    wt f i.val + G.w x = wt f j.val := by
  rw [edge_apply] at h
  split at h
  · next he => exact he.2
  · exact (h rfl).elim

theorem edge_prod (G : Model d) (n : ℕ) (u : Factors d) (f : Profile k)
    (xs : List (Fin d)) (a b : Row n) :
    (xs.map (edge G n u f)).prod a b =
      if b.val = a.val + xs.length ∧ Path G f a.val xs then
        eval (fun i => u (a.val+i)) (xs.map letter)
      else 0 := by
  induction xs generalizing a with
  | nil =>
    have h : Path G f a.val [] := by simp [Path]
    simp only [List.map_nil,List.prod_nil,Matrix.one_apply,List.length_nil,add_zero,
      h,and_true,eval_nil,Fin.val_inj,eq_comm (a := b)]
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply]
    by_cases ha : a.val < n
    · let j : Row n := ⟨a.val+1,Nat.succ_lt_succ ha⟩
      rw [sum_eq_single_of_mem j (mem_univ _) (by
        intro i _ hi
        have hne : i.val ≠ a.val+1 := fun h => hi (Fin.ext h)
        simp [edge_apply,hne])]
      rw [ih,edge_apply,List.length_cons,path_cons,List.map_cons,eval_cons]
      have hs : (fun i => u (a.val + (i+1))) = fun i => u (a.val+1+i) :=
        funext fun i => congrArg u (by omega)
      rw [show a.val + (xs.length+1) = a.val+1+xs.length by omega,hs]
      simp only [j,true_and,Nat.add_zero]
      by_cases h₁ : wt f a.val + G.w x = wt f (a.val+1)
      · by_cases h₂ : b.val = a.val + 1 + xs.length ∧ Path G f (a.val+1) xs <;>
          simp [h₁,h₂]
      · simp [h₁]
    have hne : ∀ i : Row n, i.val ≠ a.val+1 := by intro i; omega
    have hoff : b.val ≠ a.val + (x :: xs).length := by rw [List.length_cons]; omega
    rw [if_neg (fun h => hoff h.1)]
    exact sum_eq_zero fun i _ => by simp [edge_apply,hne i]

def corner (r : ℕ) (f : Profile k) : Mat k →ₗ[ℚ] ℚ :=
  if hr : r ≤ k then
    if Tail f r then Matrix.entryLinearMap ℚ ℚ 0 ⟨r,Nat.lt_succ_of_le hr⟩ else 0
  else 0

theorem corner_prod (G : Model d) (u : Factors d) (f : Profile k) (r : ℕ)
    (xs : List (Fin d)) :
    corner r f (xs.map (edge G k u f)).prod =
      if total G xs ≤ k ∧ f = profile G k xs then coeff r u (xs.map letter) else 0 := by
  by_cases hr : r ≤ k
  · simp only [corner,dif_pos hr]
    by_cases he : r = xs.length
    · subst r
      by_cases h : total G xs ≤ k ∧ f = profile G k xs
      · rw [if_pos h]
        rcases h with ⟨ht,rfl⟩
        rw [if_pos (profile_tail G k xs),Matrix.entryLinearMap_apply,edge_prod]
        simp [profile_path ht,coeff]
      rw [if_neg h]
      by_cases ht : Tail f xs.length
      · have hp : ¬Path G f 0 xs := fun hp => h ⟨hp.bound,hp.eq_profile ht⟩
        rw [if_pos ht,Matrix.entryLinearMap_apply,edge_prod]
        simp [hp]
      rw [if_neg ht,LinearMap.zero_apply]
    · by_cases ht : Tail f r
      · rw [if_pos ht,Matrix.entryLinearMap_apply,edge_prod]
        simp [he,coeff,Ne.symm he]
      simp [ht,coeff,Ne.symm he]
  rw [corner,dif_neg hr,LinearMap.zero_apply]
  split
  · next h =>
      have hn := (length_le_total G xs).trans h.1
      simp [coeff,show xs.length ≠ r by omega]
  · rfl

theorem corner_sum (G : Model d) (u : Factors d) (k r : ℕ) (xs : List (Fin d)) :
    (∑ f : Profile k, corner r f (xs.map (edge G k u f)).prod) =
      if total G xs ≤ k then coeff r u (xs.map letter) else 0 := by
  by_cases hx : total G xs ≤ k <;> simp [corner_prod,hx]

#print axioms edge_prod
#print axioms corner_prod
#print axioms corner_sum
end Blocks
end Cyclic.Orders.Nil.Model
end
