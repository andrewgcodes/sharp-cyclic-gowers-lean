import OrdersLayersQuantDegree

/-! Each coordinate of a partial ordered product grows by at most
a fixed polynomial of the earlier weights, independently of the number
of axes already collected. Sum those increments before raising weights. -/
noncomputable section
namespace Cyclic.Orders.Nil
open LineBound
set_option autoImplicit false
variable {d k a q : ℕ} {M : ℝ}

namespace LineBound
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Vec d}

lemma Poly.at_power (hf : Poly k f) (hm : 1 ≤ M) (hc : cost k ≤ M)
    (hb : Ball f (M^a)) {x : E} (hx : ‖x‖ ≤ M^q) :
    ‖f x‖ ≤ M^(1+a+q*k) := by
  have hp := zero_le_one.trans hm
  have h := hf.grow (pow_nonneg hp _) hb (one_le_pow₀ hm) _ hx
  rw [pow_add,pow_add,pow_one,pow_mul]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (pow_nonneg hp _)) (by positivity))

def enc (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 1+(1+1+enc k j*k)

end LineBound

namespace Raw
variable (R : Raw d)

private lemma axis_unit (x : Vec d) (hx : ‖x‖ ≤ 1) (i : Fin d) :
    ‖axis i (x i)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  by_cases he : j = i
  · subst j
    rw [axis_self]
    exact (norm_le_pi_norm x i).trans hx
  simp [axis,he]

private def below (i : Fin d) (x : Vec d) : Vec d :=
  fun j => if R.w j < R.w i then x j else 0

lemma mul_at (x y : Vec d) (i : Fin d) :
    R.mul x y i = x i + R.mul (R.below i x) y i := by
  have he : R.Agree (R.w i) x (R.below i x) :=
    fun _ hj => (if_pos hj).symm
  have h := R.cross_congr (R.law i) he (show R.Agree (R.w i) y y from fun _ _ => rfl)
  have hz : R.below i x i = 0 := if_neg (lt_irrefl _)
  rw [hz] at h
  linarith only [h]

theorem collect_bound (hs : R.step = k)
    (hm : 1 ≤ M) (hc : cost k ≤ M) (hd : (d:ℝ) ≤ M)
    (hb : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖R.mul x y‖ ≤ M)
    (x : Vec d) (hx : ‖x‖ ≤ 1) (j : ℕ) :
    ∀ n, n ≤ d → ∀ i, R.w i ≤ j → ‖R.collect x n i‖ ≤ M^(enc k j) := by
  have hball : Ball (fun z : Vec d × Vec d => R.mul z.1 z.2) (M^1) := by
    intro z hz
    rw [Prod.norm_def,max_le_iff] at hz
    rw [pow_one]
    exact hb _ _ hz.1 hz.2
  have hm' := zero_le_one.trans hm
  induction j with
  | zero => exact fun _ _ i hi => ((R.positive i).not_gt (Nat.lt_one_iff.mpr
      (Nat.eq_zero_of_le_zero hi))).elim
  | succ j ih =>
    intro n hn i hi
    let L := M^(1+1+enc k j*k)
    have hL : 0 ≤ L := by unfold L; positivity
    have ht : ‖R.collect x n i‖ ≤ (n:ℝ) * L := by
      induction n with
      | zero => simp [collect]
      | succ m rec =>
        have hmd : m < d := by omega
        let p : Fin d := ⟨m,hmd⟩
        have hlow : ‖R.below i (R.collect x m)‖ ≤ M^(enc k j) := by
          refine (pi_norm_le_iff_of_nonneg (pow_nonneg hm' _)).mpr fun l => ?_
          by_cases hl : R.w l < R.w i
          · rw [below,if_pos hl]
            exact ih m hmd.le l (by omega)
          rw [below,if_neg hl,norm_zero]
          exact pow_nonneg hm' _
        have hpair : ‖(R.below i (R.collect x m),axis p (x p))‖ ≤ M^(enc k j) := by
          rw [Prod.norm_def]
          exact max_le hlow ((axis_unit x hx p).trans (one_le_pow₀ hm))
        have hstep := (R.mul_poly hs).at_power hm hc hball hpair
        rw [collect,dif_pos hmd,R.mul_at,Nat.cast_succ,add_mul,one_mul]
        exact (norm_add_le _ _).trans (add_le_add (rec hmd.le)
          ((norm_le_pi_norm _ _).trans hstep))
    have hn' : (n:ℝ) ≤ d := by exact_mod_cast hn
    rw [enc,pow_add,pow_one]
    exact ht.trans (mul_le_mul_of_nonneg_right (hn'.trans hd) hL)

theorem encode_ball (hs : R.step = k)
    (hm : 1 ≤ M) (hc : cost k ≤ M) (hd : (d:ℝ) ≤ M)
    (hb : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖R.mul x y‖ ≤ M) : Ball R.encode (M^(enc k k)) := by
  intro x hx
  exact (pi_norm_le_iff_of_nonneg (pow_nonneg (zero_le_one.trans hm) _)).mpr fun i =>
    R.collect_bound hs hm hc hd hb x hx k d le_rfl i ((R.degree i).trans_eq hs)

#print axioms collect_bound
#print axioms encode_ball
end Raw
end Cyclic.Orders.Nil
end
