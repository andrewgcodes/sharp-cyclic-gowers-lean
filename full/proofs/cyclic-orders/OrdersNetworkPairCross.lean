import OrdersNetworkPairSlots

/-! Subtracting the two copies of a weighted cross polynomial gains one
degree. Indeed every term in the difference contains a difference
coordinate, which has weight one less in the paired model. -/

noncomputable section
namespace Cyclic.Orders.Nil.Pair
open Finset MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d k a : ℕ} (G : Model d)

private lemma extra (i j : Fin d) :
    Cross (weight G) (G.w i + G.w j - 1) (fun x y =>
      sndVec G x i * sndVec G y j - fstVec G x i * fstVec G y j) := by
  let w := weight G
  have h₁ : Cross w (G.w i + G.w j - 1) (fun x y => diffVec G x i * fstVec G y j) := by
    by_cases h : 2 ≤ G.w i
    · simp only [diffVec,dif_pos h]
      exact (Coord.Cross.pair (w := w) (key G (.inr ⟨i,h⟩)) (key G (.inl j))).mono
        (by simp only [w,weight_key,wt];omega)
    simp only [diffVec,dif_neg h,zero_mul]
    exact .zero
  have h₂ : Cross w (G.w i + G.w j - 1) (fun x y => fstVec G x i * diffVec G y j) := by
    by_cases h : 2 ≤ G.w j
    · simp only [diffVec,dif_pos h]
      exact (Coord.Cross.pair (w := w) (key G (.inl i)) (key G (.inr ⟨j,h⟩))).mono
        (by simp only [w,weight_key,wt];omega)
    simp only [diffVec,dif_neg h,mul_zero]
    exact .zero
  have h₃ : Cross w (G.w i + G.w j - 1) (fun x y => diffVec G x i * diffVec G y j) := by
    by_cases hi : 2 ≤ G.w i
    · by_cases hj : 2 ≤ G.w j
      · simp only [diffVec,dif_pos hi,dif_pos hj]
        exact (Coord.Cross.pair (w := w) (key G (.inr ⟨i,hi⟩)) (key G (.inr ⟨j,hj⟩))).mono
          (by simp only [w,weight_key,wt];omega)
      simp only [diffVec,dif_neg hj,mul_zero]
      exact .zero
    simp only [diffVec,dif_neg hi,zero_mul]
    exact .zero
  convert (h₁.add h₂).add h₃ using 1
  funext x y
  simp only [sndVec,Pi.add_apply]
  ring

lemma cross_left {f : Vec d → Vec d → ℝ} (hf : Cross G.w k f) :
    Cross (weight G) k (fun x y => f (fstVec G x) (fstVec G y)) := by
  induction hf with
  | zero => exact .zero
  | pair i j =>
    exact (Coord.Cross.pair (w := weight G) (key G (.inl i)) (key G (.inl j))).mono
      (by simp [wt])
  | left i _ ih => exact (ih.left (key G (.inl i))).mono (by simp [wt])
  | right i _ ih => exact (ih.right (key G (.inl i))).mono (by simp [wt])
  | scale r _ ih => exact ih.scale r
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.mono h

lemma cross_diff {f : Vec d → Vec d → ℝ} (hf : Cross G.w k f) :
    Cross (weight G) (k-1) (fun x y =>
      f (sndVec G x) (sndVec G y) - f (fstVec G x) (fstVec G y)) := by
  induction hf with
  | zero => simp only [sub_self];exact .zero
  | pair i j => exact extra G i j
  | @left n f i hf ih =>
    by_cases hn : n = 0
    · simp only [G.cross_vanish hf (G.level_one _) (G.level_one _) (by omega),mul_zero,sub_self]
      exact .zero
    have hr := (ih.mono (Nat.sub_le n 1)).add (cross_left G hf)
    simp only [sub_add_cancel] at hr
    have ht : Cross (weight G) (G.w i + n - 1)
        (fun x y => diffVec G x i * f (sndVec G x) (sndVec G y)) := by
      by_cases hi : 2 ≤ G.w i
      · simp only [diffVec,dif_pos hi]
        exact (hr.left (key G (.inr ⟨i,hi⟩))).mono (by simp only [weight_key,wt]; omega)
      simp only [diffVec,dif_neg hi,zero_mul]
      exact .zero
    convert ht.add ((ih.left (key G (.inl i))).mono (by simp only [weight_key,wt];omega)) using 1
    funext x y
    change (fstVec G x i + diffVec G x i)*_ - fstVec G x i*_ = _ + fstVec G x i*_
    ring
  | @right n f i hf ih =>
    by_cases hn : n = 0
    · simp only [G.cross_vanish hf (G.level_one _) (G.level_one _) (by omega),mul_zero,sub_self]
      exact .zero
    have hr := (ih.mono (Nat.sub_le n 1)).add (cross_left G hf)
    simp only [sub_add_cancel] at hr
    have ht : Cross (weight G) (G.w i + n - 1)
        (fun x y => diffVec G y i * f (sndVec G x) (sndVec G y)) := by
      by_cases hi : 2 ≤ G.w i
      · simp only [diffVec,dif_pos hi]
        exact (hr.right (key G (.inr ⟨i,hi⟩))).mono (by simp only [weight_key,wt]; omega)
      simp only [diffVec,dif_neg hi,zero_mul]
      exact .zero
    convert ht.add ((ih.right (key G (.inl i))).mono (by simp only [weight_key,wt];omega)) using 1
    funext x y
    change (fstVec G y i + diffVec G y i)*_ - fstVec G y i*_ = _ + fstVec G y i*_
    ring
  | scale r _ ih => simp only [← mul_sub]; exact ih.scale r
  | add _ _ ih ig =>
    convert ih.add ig using 1
    funext x y
    ring
  | mono h _ ih => exact ih.mono (Nat.sub_le_sub_right h 1)

#print axioms cross_diff
end Cyclic.Orders.Nil.Pair
end
