import OrdersShortGradedOrder

/-! Only axial swaps of total weight k can survive a weight-k
functional in the graded law. The original commutator test kills
exactly these swaps, since the discarded terms have lower weight. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance.Test
open Finset Sharp.Vertical
open scoped Classical BigOperators
set_option autoImplicit false
variable {d n : ℕ} {G : Model d}
variable (L : Test G) (M : Graded G)

lemma paired_eq {x y : Vec d} (he : ∀ i, G.w i = L.k → x i = y i) :
    pairing L.l x = pairing L.l y := by
  change (∑ i, (L.l i:ℝ)*x i) = ∑ i, (L.l i:ℝ)*y i
  apply sum_congr rfl
  intro i _
  by_cases hi : G.w i = L.k
  · rw [he i hi]
  simp [L.support i hi]

lemma paired_dil (t : ℝ) (x : Vec d) :
    pairing L.l (dil G t x) = t^L.k * pairing L.l x := by
  change (∑ i, (L.l i:ℝ)*dil G t x i) = t^L.k * ∑ i, (L.l i:ℝ)*x i
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : G.w i = L.k
  · rw [dil,hi,mul_left_comm]
  simp [L.support i hi]

lemma graded_remainder :
    Cross G.w (L.k-1) (fun x y => pairing L.l (G.mul x y) - pairing L.l (M.op x y)) := by
  let F := fun (i : Fin d) (x y : Vec d) => (L.l i:ℝ)*(G.mul x y i - M.op x y i)
  have h (i : Fin d) : Cross G.w (L.k-1) (F i) := by
    by_cases he : G.w i = L.k
    · rw [← he]
      simpa only [F,Rat.cast_intCast] using (M.rem i).scale (L.l i:ℚ)
    simp only [F,L.support i he,Int.cast_zero,zero_mul]
    exact .zero
  convert Coord.Cross.sum h using 1
  funext x y
  simp only [F,mul_sub,sum_sub_distrib]
  rfl

lemma comm_cost {a b : ℕ} {x y : Vec d} (he : L.k ≤ a+b)
    (hx : G.level a x) (hy : G.level b y) :
    pairing L.l (G.mul x y) - pairing L.l (G.mul y x) = pairing L.l (G.comm x y) := by
  have ht := G.level_comm hx hy
  have hh : pairing L.l (G.mul x y) = pairing L.l (G.comm x y + G.mul y x) := by
    apply L.paired_eq
    intro i hi
    have h := G.mul_low ht (G.level_one (G.mul y x)) i (by omega)
    rw [Model.comm,G.inv_mul_cancel_right] at h
    exact h
  rw [hh,map_add,add_sub_cancel_right]

lemma swap_unit (i j : Fin d) (he : G.w i + G.w j = L.k) :
    M.swap (pairing L.l) (axis i 1) (axis j 1) = 0 := by
  have hx := G.axis_level i 1
  have hy := G.axis_level j 1
  have h1 := G.cross_vanish (L.graded_remainder M) hx hy (by have := L.pos; omega)
  have h2 := G.cross_vanish (L.graded_remainder M) hy hx (by have := L.pos; omega)
  unfold Graded.swap
  rw [← sub_eq_zero.mp h1,← sub_eq_zero.mp h2,L.comm_cost he.ge hx hy,L.kills i j he]

lemma swap_hom (x y : Vec d) (t : ℝ) :
    M.swap (pairing L.l) (dil G t x) (dil G t y) = t^L.k * M.swap (pairing L.l) x y := by
  rw [Graded.swap,M.hom,M.hom,L.paired_dil,L.paired_dil,← mul_sub]
  rfl

lemma swap_clear (h : M.Stable (pairing L.l) (n+1)) (i j : Fin d)
    (hi : n ≤ G.w i) (s t : ℝ) : M.swap (pairing L.l) (axis i s) (axis j t) = 0 := by
  have hz : M.swap (pairing L.l) (axis i 1) (axis j 1) = 0 := by
    by_cases he : G.w i+G.w j = L.k
    · exact L.swap_unit M i j he
    have hmul := L.swap_hom M (axis i 1) (axis j 1) 2
    rw [dil_axis,dil_axis,mul_one,mul_one,h.swap_axis i j hi,← mul_assoc,← pow_add] at hmul
    exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr hmul))).resolve_left
      (sub_ne_zero.mpr ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.ne he))
  rw [h.swap_axis i j hi,hz,mul_zero,mul_zero]

theorem graded_add (x y : Vec d) : pairing L.l (M.op x y) = pairing L.l x + pairing L.l y := by
  have htop : M.Stable (pairing L.l) (G.step+1) := by
    intro z v hz
    rw [G.level_end hz,M.id_left,M.id_right,map_zero,zero_add,add_zero]
    exact ⟨rfl,rfl⟩
  have h : M.Stable (pairing L.l) 1 := by
    apply Nat.decreasingInduction (motive := fun m _ => M.Stable (pairing L.l) m)
      _ htop (by omega)
    intro m _ ih
    apply Graded.stable_of_axes
    intro i hi s
    exact ih.axis_stable i hi s (fun j t => L.swap_clear M ih i j hi s t)
  exact (h x y (G.level_one _)).1

#print axioms graded_remainder
#print axioms swap_clear
#print axioms graded_add
end Cyclic.Orders.Nil.Balance.Test
end
