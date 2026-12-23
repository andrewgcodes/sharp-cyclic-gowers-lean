import SharpControlPowers

/-! Lattice detection implies genuine injectivity on the real covers.
Each nonzero power map has roots by triangular solution. A possible
kernel element would consequently have integral roots of all orders. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d e n k : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}
  {x y : Vec d}

lemma pow_agree (h : G.Agree k x y) (n : ℕ) :
    G.Agree k (G.pow x n) (G.pow y n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact G.mul_agree ih h

lemma pow_diff (h : G.Agree k x y) (n : ℕ) (i : Fin d) (hi : G.w i ≤ k) :
    G.pow x n i - G.pow y n i = n*(x i - y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := G.cross_congr (G.law i)
      (x := G.pow x n) (x' := G.pow y n) (y := x) (y' := y)
      (fun j hj => pow_agree h n j (hj.trans_le hi)) (fun j hj => h j (hj.trans_le hi))
    rw [G.pow_succ,G.pow_succ,Nat.cast_succ]
    linarith

lemma root_exists (G : Model d) (hn : 0 < n) (x : Vec d) :
    ∃ y, G.pow y n = x := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have aux (k : ℕ) : ∃ y, G.Agree k (G.pow y n) x := by
    induction k with
    | zero => exact ⟨0,fun _ hi => by omega⟩
    | succ k ih =>
      obtain ⟨y,hy⟩ := ih
      let z := y + (n:ℝ)⁻¹ • (x - G.pow y n)
      have hz : G.Agree k z y := by
        intro i hi
        simp [z,hy i hi]
      refine ⟨z,fun i hi => ?_⟩
      have h := pow_diff hz n i (by omega)
      simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
        add_sub_cancel_left,mul_inv_cancel_left₀ hne] at h
      exact sub_left_inj.mp h
  obtain ⟨y,hy⟩ := aux 4
  exact ⟨y,funext fun i => hy i (Nat.lt_succ_of_le (G.degree i))⟩

lemma zero_pow_model (G : Model d) (n : ℕ) : G.pow 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [G.pow_succ,G.mul_zero,ih]

lemma pow_low (h : G.level k x) (n : ℕ) (i : Fin d) (hi : G.w i ≤ k) :
    G.pow x n i = n*x i := by
  have he := pow_diff (G := G) (y := 0) (show G.Agree k x 0 from h) n i hi
  simpa [zero_pow_model] using he

lemma pow_eq_zero (hn : 0 < n) (h : G.pow x n = 0) : x = 0 := by
  suffices ∀ k, G.level k x from G.level_four (this 4)
  intro k
  induction k with
  | zero => intro _ hi; omega
  | succ k ih =>
    intro i hi
    have he := pow_low ih n i (by omega)
    rw [h,Pi.zero_apply] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

lemma no_small_power (hx : integral x) (h : ‖G.pow x n‖ < n) : x = 0 := by
  suffices ∀ k, G.level k x from G.level_four (this 4)
  intro k
  induction k with
  | zero => intro _ hi;omega
  | succ k ih =>
    intro i hi
    have he := (abs_coord_le (G.pow x n) i).trans_lt h
    rw [pow_low ih n i (by omega),abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at he
    have ha : |x i| < 1 := by
      by_contra! h'
      exact he.not_ge (le_mul_of_one_le_right (Nat.cast_nonneg _) h')
    obtain ⟨z,hz⟩ := hx i
    rw [hz,abs_lt] at ha
    have h₁ : (-1 : ℤ) < z := by exact_mod_cast ha.1
    have h₂ : z < (1 : ℤ) := by exact_mod_cast ha.2
    simp [hz,show z = 0 by omega]

theorem Filtered.injective (h : Filtered G J φ) (hd : ∀ x, integral (φ x) → integral x) :
    Function.Injective φ := by
  have hz (z : Vec d) (he : φ z = 0) : z = 0 := by
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    have hn' : 0 < n := Nat.cast_pos.mp ((norm_nonneg z).trans_lt hn)
    obtain ⟨w,hw⟩ := root_exists G hn' z
    have h0 := pow_eq_zero (G := J) (x := φ w) hn' (by rw [← h.pow,hw,he])
    have hi := hd w (by rw [h0];exact integral_zero)
    have hw0 := no_small_power (G := G) (n := n) hi (by rwa [hw])
    rw [← hw,hw0,zero_pow_model]
  intro a b he
  have h0 := hz (G.mul (G.inv a) b) (by rw [h.mul,h.inv,he,J.inv_mul])
  exact (G.inv_inv a).symm.trans (G.inv_unique h0)

#print axioms root_exists
#print axioms Filtered.injective
end Cyclic.Sharp.Transfer
