import SharpControlAxisHit

/-!
# Removing the resonant leading term

The second and third binomial polynomials are integer-valued on the
whole of ℤ. Subtracting the leading difference times the appropriate
binomial preserves the projected orbit at every integer time.
-/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Finset
set_option autoImplicit false
variable {d p : ℕ} {G : Model d}

lemma binom_two (n : ℤ) : ∃ m : ℤ, (n:ℝ)*((n:ℝ)-1)/2 = m := by
  induction n using Int.induction_on with
  | zero => exact ⟨0,by norm_num⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨m+n,by push_cast at hm ⊢;rw [← hm];ring⟩
  | pred n ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨m+n+1,by push_cast at hm ⊢;rw [← hm];ring⟩

lemma binom_three (n : ℤ) : ∃ m : ℤ, (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)/6 = m := by
  induction n using Int.induction_on with
  | zero => exact ⟨0,by norm_num⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨b,hb⟩ := binom_two n
    exact ⟨m+b,by push_cast at hm hb ⊢;rw [← hm,← hb];ring⟩
  | pred n ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨b,hb⟩ := binom_two (-↑n-1)
    exact ⟨m-b,by push_cast at hm hb ⊢;rw [← hm,← hb];ring⟩

lemma deg_int : curveGrading.deg 1 (fun n => (n:ℝ)) := ⟨Polynomial.X,by simp,by simp⟩

lemma Cycle.residual (g : Cycle G p) (i : Fin d)
    (hm : ∃ m : ℤ, lead (G.w i) g.path i = m) :
    ∃ b : ℤ → ℝ, curveGrading.deg (G.w i - 1) b ∧ b 0 = 0 ∧
      ∀ n, ∃ z : ℤ, b n - g.path n i = z := by
  obtain ⟨m,hm⟩ := hm
  obtain ⟨c,hc⟩ := curve_expansion (k := G.w i) (f := fun n => g.path n i) (g.curve i)
  have hz : c 0 = 0 := by
    have hh := (hc 0).symm
    rw [sum_eq_single 0] at hh
    · simpa [g.zero] using hh
    · exact fun a _ ha => by simp [zero_pow ha]
    · simp
  have hk : G.w i = 1 ∨ G.w i = 2 ∨ G.w i = 3 := by
    have := G.positive i
    have := G.degree i
    omega
  rcases hk with hk|hk|hk
  · simp only [hk,sum_range_succ,sum_range_zero,hz,zero_mul,zero_add,pow_one] at hc
    simp only [hk,lead,Pi.sub_apply,hc] at hm
    refine ⟨fun _ => 0,curveGrading.const _,rfl,fun n => ⟨-m*n,?_⟩⟩
    rw [hc,Int.cast_mul,Int.cast_neg,← hm]
    push_cast
    ring
  · simp only [hk,sum_range_succ,sum_range_zero,hz,zero_mul,zero_add,pow_one] at hc
    simp only [hk,lead,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc] at hm
    rw [hk]
    refine ⟨fun n => (c 1+c 2)*n,curveGrading.scale _ deg_int,by simp,fun n => ?_⟩
    obtain ⟨z,hz⟩ := binom_two n
    refine ⟨-m*z,?_⟩
    rw [hc,Int.cast_mul,Int.cast_neg,← hm,← hz]
    push_cast
    ring
  simp only [hk,sum_range_succ,sum_range_zero,hz,zero_mul,zero_add,pow_one] at hc
  simp only [hk,lead,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hc] at hm
  rw [hk]
  refine ⟨fun n => (c 1-2*c 3)*n + (c 2+3*c 3)*(n:ℝ)^2,
    curveGrading.add (curveGrading.mono (show 1 ≤ 2 by decide) (curveGrading.scale _ deg_int))
      (curveGrading.scale _ (curveGrading.pow deg_int 2)),by simp,fun n => ?_⟩
  obtain ⟨z,hz⟩ := binom_three n
  refine ⟨-m*z,?_⟩
  rw [hc,Int.cast_mul,Int.cast_neg,← hm,← hz]
  push_cast
  ring

theorem Cycle.correct (g : Cycle G p) (i : Fin d)
    (hm : ∃ m : ℤ, lead (G.w i) g.path i = m) :
    ∃ g' : Cycle G p, (∀ n, G.EquivMod (g.path n) (g'.path n)) ∧
      curveGrading.deg (G.w i - 1) (fun n => g'.path n i) := by
  obtain ⟨b,hb,hz,he⟩ := g.residual i hm
  let a := fun n => axis i (b n - g.path n i)
  have ha : G.Curve a := by
    intro j
    change curveGrading.deg (G.w j) (fun n => a n j)
    by_cases hj : j = i
    · subst j
      simp only [a,axis_self]
      exact curveGrading.sub (curveGrading.mono (Nat.sub_le _ _) hb) (g.curve i)
    simp only [a,axis,if_neg hj]
    exact curveGrading.const _
  have hv (n) : G.EquivMod (g.path n) (G.mul (g.path n) (a n)) := by
    obtain ⟨z,ht⟩ := he n
    exact G.equiv_mul (by unfold a; rw [ht];exact axis_int _ _) _
  have h0 : G.mul (g.path 0) (a 0) = 0 := by
    simp only [g.zero,G.zero_mul,a,hz,Pi.zero_apply,sub_zero]
    funext j;simp [axis]
  let g' : Cycle G p :=
    ⟨_,g.curve.mul ha,h0,fun x y hxy => (hv x).symm.trans ((g.periodic x y hxy).trans (hv y))⟩
  have heq : (fun n => g'.path n i) = b := by
    funext n
    change G.mul _ (axis i _) i = _
    rw [G.mul_low (G.level_one _) (G.axis_level _ _) _ (by omega),axis_self,add_sub_cancel]
  exact ⟨g',hv,heq.symm ▸ hb⟩

#print axioms Cycle.correct
end Cyclic.Sharp.Balance
