import SharpDenomBalanceLabels

/-! Ordered continuous cocycles on a vector group. Symmetry forces
vanishing by peeling off the last coordinate. The skew part is additive
and continuous, so the unit pairs determine the entire law. -/

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

structure OrderedCocycle (f : Vec d → Vec d → ℝ) : Prop where
  law : ∀ x y z, f x y + f (x+y) z = f y z + f x (y+z)
  ord : ∀ x y, (∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) → f x y = 0
  cont : Continuous (Function.uncurry f)

namespace OrderedCocycle
open Finset
variable {f : Vec d → Vec d → ℝ} (h : OrderedCocycle f)
include h

theorem skew_add (x y z : Vec d) :
    f (x+y) z - f z (x+y) = (f x z - f z x) + (f y z - f z y) := by
  have h₁ := h.law x y z
  have h₂ := h.law z x y
  have h₃ := h.law x z y
  rw [add_comm z x] at h₂
  rw [add_comm z y] at h₃
  linarith only [h₁,h₂,h₃]

theorem skew_zero {z : Vec d}
    (he : ∀ i, f (axis i 1) z = f z (axis i 1)) (x : Vec d) : f x z = f z x := by
  let g := AddMonoidHom.mk' (fun y => f y z - f z y) (fun a b => h.skew_add a b z)
  have hc : Continuous g :=
    (h.cont.comp (continuous_id.prodMk continuous_const)).sub
      (h.cont.comp (continuous_const.prodMk continuous_id))
  apply sub_eq_zero.mp
  change g x = 0
  rw [← unit_expansion x,map_sum]
  refine sum_eq_zero (fun i _ => ?_)
  rw [map_real_smul g hc,show g (axis i 1) = 0 from sub_eq_zero.mpr (he i),smul_zero]

theorem symmetric (he : ∀ i j, f (axis i 1) (axis j 1) = 0) (x y : Vec d) :
    f x y = f y x := by
  exact h.skew_zero (fun i => (h.skew_zero (fun j => by rw [he,he]) y).symm) x

theorem symm_zero (hs : ∀ x y, f x y = f y x) (x y : Vec d) : f x y = 0 := by
  suffices ∀ S : Finset (Fin d), ∀ x y : Vec d,
      (∀ i, i ∉ S → x i = 0) → (∀ i, i ∉ S → y i = 0) → f x y = 0 from
    this univ x y (by simp) (by simp)
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro x y hx _
    exact h.ord x y fun i _ hi _ => (hi (hx i (notMem_empty i))).elim
  | insert i S hi ih =>
    intro x y hx hy
    let a := axis i (x i)
    let b := axis i (y i)
    let u := x-a
    let v := y-b
    have step (z : Vec d) (hz : ∀ j, j ∉ insert i S → z j = 0) (j) (hj : j ∉ S) :
        (z-axis i (z i)) j = 0 := by
      by_cases hj' : j = i
      · simp [hj']
      · simp [axis,hj',hz j (by simp [hj',hj])]
    have hu : ∀ j, j ∉ S → u j = 0 := step x hx
    have hv : ∀ j, j ∉ S → v j = 0 := step y hy
    have right (c : Vec d) (hc : ∀ j, j ∉ S → c j = 0) (t : ℝ) :
        f c (axis i t) = 0 :=
      h.ord _ _ fun j k hj hk => by
        rw [axis_support hk]
        exact (hi j (by by_contra hj'; exact hj (hc j hj'))).le
    have huv := ih u v hu hv
    have hvb : f v b = 0 := right _ hv _
    have hua : f u a = 0 := right _ hu _
    have hav : f a v = 0 := (hs a v).trans (right _ hv _)
    have hab : f a b = 0 := h.ord _ _ fun j k hj hk => by
      rw [show j = i from axis_support hj, show k = i from axis_support hk]
    have hc : f (u+v) (a+b) = 0 := by
      have ha : a+b = axis i (x i+y i) := by
        funext j
        by_cases hh : j = i <;> simp [a,b,axis,hh]
      rw [ha]
      exact right _ (fun j hj => by rw [Pi.add_apply,hu j hj,hv j hj,zero_add]) _
    have h₁ := h.law u a (v+b)
    have h₂ := h.law a v b
    have h₃ := h.law v a b
    have h₄ := h.law u v (a+b)
    rw [add_comm a v] at h₂
    rw [hs v a] at h₃
    rw [show u+a=x from sub_add_cancel _ _,show v+b=y from sub_add_cancel _ _] at h₁
    rw [show v+b=y from sub_add_cancel _ _] at h₂
    rw [add_left_comm v a b,show v+b=y from sub_add_cancel _ _] at h₄
    linarith only [h₁,h₂,h₃,h₄,huv,hvb,hua,hav,hab,hc]

theorem zero (he : ∀ i j, f (axis i 1) (axis j 1) = 0) (x y : Vec d) :
    f x y = 0 := h.symm_zero (h.symmetric he) x y

theorem bilinear : ∃ A : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] ℝ, ∀ x y, f x y = A x y := by
  let A := LinearMap.mk₂ ℝ (fun x y : Vec d =>
      ∑ i, ∑ j, f (axis i 1) (axis j 1) * (x i * y j))
    (by intro x y z; simp [add_mul,mul_add,sum_add_distrib])
    (by intro c x y; simp [mul_sum,mul_assoc,mul_left_comm])
    (by intro x y z; simp [mul_add,sum_add_distrib])
    (by intro c x y; simp [mul_sum,mul_left_comm])
  have hA : OrderedCocycle (fun x y => f x y - A x y) := by
    constructor
    · intro x y z
      simp only [map_add,LinearMap.add_apply]
      linarith only [h.law x y z]
    · intro x y hxy
      rw [h.ord x y hxy]
      apply sub_eq_zero.mpr
      symm
      change (∑ i, ∑ j, f (axis i 1) (axis j 1) * (x i * y j)) = 0
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      by_cases hxi : x i = 0
      · rw [hxi,zero_mul,mul_zero]
      by_cases hyj : y j = 0
      · rw [hyj,mul_zero,mul_zero]
      rw [h.ord _ _ (fun _ _ h₁ h₂ => by
        rw [axis_support h₁,axis_support h₂]
        exact hxy i j hxi hyj),zero_mul]
    · apply h.cont.sub
      change Continuous (fun z : Vec d × Vec d =>
        ∑ i, ∑ j, f (axis i 1) (axis j 1) * (z.1 i * z.2 j))
      fun_prop
  refine ⟨A, fun x y => sub_eq_zero.mp (hA.zero ?_ x y)⟩
  intro i j
  change f (axis i 1) (axis j 1) -
    (∑ k, ∑ l, f (axis k 1) (axis l 1) * (axis i 1 k * axis j 1 l)) = 0
  simp [axis]

#print axioms zero
#print axioms bilinear
end OrderedCocycle
end Cyclic.Sharp.Balance
end
