import OrdersCoordNearFourColumn

/-! Pointwise reconstruction from a small matrix displacement.
Agreement of the pair rows is forced by an integer gap, before
any use of the final phase. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
open Coord.Resolution (IsZ)
open Finset
open scoped Matrix Classical
set_option autoImplicit false
variable {r s : ℕ} {R d D : ℝ}

lemma integer_gap {z : ℝ} (hz : IsZ z) (h : |z| < 1) : z = 0 := by
  obtain ⟨z,rfl⟩ := hz
  have ht : |z| < 1 := by exact_mod_cast h
  rw [abs_lt] at ht
  simp [show z = 0 by omega]

lemma round_product {x y x' y' v : ℝ} (hR : 1 ≤ R) (hd : (2*R+2)*d < 1) (hd' : 0 ≤ d)
    (hx : |x| ≤ R) (hy : |y| ≤ R)
    (hu : |x'-x| ≤ d) (hw : |y'-y| ≤ d) (hv : |v-x*y| ≤ d)
    (hi : IsZ (v-x'*y')) : v = x'*y' := by
  have h1 : d ≤ 1 := by nlinarith
  have hx' : |x'| ≤ R+1 := by
    calc
      _ ≤ |x'-x| + |x| := by simpa using abs_add_le (x'-x) x
      _ ≤ _ := add_le_add (hu.trans h1) hx |>.trans_eq (add_comm _ _)
  apply sub_eq_zero.mp
  apply integer_gap hi
  calc
    |v - x'*y'| = |(v-x*y) - (x'-x)*y - x'*(y'-y)| := by congr 1; ring
    _ ≤ |v-x*y| + |(x'-x)*y| + |x'*(y'-y)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ d + d*R + (R+1)*d := by rw [abs_mul,abs_mul]; gcongr
    _ = (2*R+2)*d := by ring
    _ < 1 := hd

lemma small_action {X : Vec r} {Y : Vec s} (hR : 1 ≤ R) (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R)
    (h : ℝ) (A : ShearMatrix r s) (ha : (shear r s).Valid 1 (fun _ => A))
    (hD : 0 ≤ D) (he : ∀ i j, |A i j - (if i=j then 1 else 0)| ≤ D)
    (hsize : (Fintype.card (Letter r s) : ℝ)*(D*R^2) ≤ d) (i : Letter r s) :
    |(A *ᵥ col X Y (square X) h) i - col X Y (square X) h i| ≤ d := by
  let c := col X Y (square X) h
  have hnon : 0 ≤ R := zero_le_one.trans hR
  have hc (j : Letter r s) (hj : j ≠ .last) : |c j| ≤ R^2 := by
    have hle := le_self_pow₀ hR (by decide : (2:ℕ) ≠ 0)
    cases j with
    | base => exact (by simp only [c,col,abs_one]; exact hR.trans hle)
    | x j => exact ((Nil.abs_coord_le X j).trans hX).trans hle
    | y j => exact ((Nil.abs_coord_le Y j).trans hY).trans hle
    | pair j l =>
      simp only [c,col,square,abs_mul,sq]
      exact mul_le_mul ((Nil.abs_coord_le X j).trans hX) ((Nil.abs_coord_le X l).trans hX)
        (abs_nonneg _) hnon
    | last => exact (hj rfl).elim
  have heq : (A *ᵥ c) i - c i = ((A-1) *ᵥ c) i := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec]; rfl
  rw [heq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _j : Letter r s, D*R^2)
  · apply sum_le_sum
    intro j _
    simp only [abs_mul,Matrix.sub_apply,Matrix.one_apply]
    by_cases hj : j = .last
    · subst j
      have hz : A i .last = if i=.last then 1 else 0 :=
        ha.off 0 i .last (by cases i <;> simp [shear,Letter.edge])
      rw [hz,sub_self,abs_zero,zero_mul]
      positivity
    exact mul_le_mul (he _ _) (hc j hj) (abs_nonneg _) hD
  simpa only [sum_const,card_univ,nsmul_eq_mul] using hsize

variable (G : Gate r s)

theorem round_column {u X : Vec (r+1)} {Y : Vec s} {c : Letter (r+1) s → ℝ}
    {h : ℝ} (hc : Whole c)
    (hR : 1 ≤ R) (hd : (2*R+2)*d < 1) (hd' : 0 ≤ d) (hX : ‖X‖ ≤ R)
    (he : ∀ i, |(G.B u *ᵥ c) i - col X Y (square X) h i| ≤ d) :
    ∃ (Z : Vec (r+1)) (W : Vec s) (g : ℝ),
      Nil.integral (Z-u) ∧ Nil.integral (W-G.J (tail Z)) ∧
      ‖Z-X‖ ≤ d ∧ ‖W-Y‖ ≤ d ∧ |g-h| ≤ d ∧ IsZ (g - Z 0 * G.phase (tail Z,W)) := by
  obtain ⟨x,y,v,l,hx,hy,hv,hl,rfl⟩ := decompose hc
  have hx' (i) : |(u+x) i-X i| ≤ d := by
    have h' := he (.x i)
    rw [G.apply_x] at h'
    exact h'
  have hv' : v = square x := by
    funext i j
    have hp := round_product hR hd hd' ((Nil.abs_coord_le X i).trans hX)
      ((Nil.abs_coord_le X j).trans hX) (hx' i) (hx' j) (he (.pair i j))
      (G.implied_square u x y v l hx hv i j)
    rw [G.apply_pair,Pi.add_apply,Pi.add_apply] at hp
    rw [square]
    linarith only [hp]
  subst v
  refine ⟨u+x,y + G.J (tail (u+x)) - G.J (tail x),_,?_,?_,?_,?_,he .last,?_⟩
  · simpa only [add_sub_cancel_left] using hx
  · rw [sub_right_comm,add_sub_cancel_right]
    exact hy.sub (G.J_integral _ (tail_integral hx))
  · apply (pi_norm_le_iff_of_nonneg hd').mpr
    intro i
    exact hx' i
  · apply (pi_norm_le_iff_of_nonneg hd').mpr
    intro j
    have h' := he (.y j)
    rw [G.apply_y] at h'
    exact h'
  exact G.apply_last u x y l hx hy hl

#print axioms round_column
#print axioms small_action
end Cyclic.Orders.NearFour.Gate
