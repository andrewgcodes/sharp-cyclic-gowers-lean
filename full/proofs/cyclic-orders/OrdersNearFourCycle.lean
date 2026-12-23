import OrdersNearFourRep

/-! Local additive errors on a long interval. We first subtract
a linear interpolation of the endpoints, then average around the
resulting cycle. The only divisions occur in the real representative
space, never in the congruence condition. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope
open Denom.Exact (IBox)
open scoped BigOperators Classical
set_option autoImplicit false
variable {r n M : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R : ℝ}

def fixEnd (f : ℕ → ℝ) (M i : ℕ) := f i - (i:ℝ) * (f M / M)

lemma cycle_error (hM : 1 ≤ M) (f : ℕ → ℝ) (_hf : f 0 = 0)
    (ha : ∀ i j, i+j ≤ M → IBox n U (f i + f j - f (i+j))) (i j : ℕ)
    (hi : i ≤ M) (hj : j < M) :
    Small U W (2 * (2:ℝ)^n)
      (fixEnd f M i + fixEnd f M j - fixEnd f M ((i+j)%M),0) := by
  have hp : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h : i+j < M
  · rw [Nat.mod_eq_of_lt h]
    have he : fixEnd f M i + fixEnd f M j - fixEnd f M (i+j) = f i + f j - f (i+j) := by
      simp only [fixEnd,Nat.cast_add];ring
    rw [he]
    exact (Small.of_box W (ha i j h.le)).mono (by linarith [show 0 ≤ (2:ℝ)^n by positivity])
  have h₁ := ha j (M-j) (by omega)
  have h₂ := ha (M-j) (i+j-M) (by omega)
  rw [show j+(M-j)=M by omega] at h₁
  rw [show M-j+(i+j-M)=i by omega] at h₂
  have h₃ := (Small.of_box W h₁).sub (Small.of_box W h₂)
  rw [Nat.mod_eq_sub_mod (by omega : M ≤ i+j),Nat.mod_eq_of_lt (by omega : i+j-M < M),two_mul]
  convert h₃ using 1
  apply Prod.ext
  · simp only [Prod.fst_sub,fixEnd,Nat.cast_sub (by omega : M ≤ i+j),Nat.cast_add]
    field_simp
    ring
  · simp

private def corrVec (U : Vec r) (z : Vec r) : Y r := (read U z,z)

private lemma cocycle {X : Type} [AddCommGroup X] [Fintype X] (g : X → Y r)
    {D : ℝ} (h : Gap U W R) (hD : 4*D ≤ R)
    (hs : ∀ x y, Small U W D (g x + g y - g (x+y))) :
    ∃ F : X → Y r, (∀ x, Small U W D (g x - F x)) ∧
      ∀ x y, Rep U W 0 (F x + F y - F (x+y)) := by
  have hex (x y) : ∃ z, ‖z‖ ≤ D ∧ Rep U W z (g x + g y - g (x+y)) := hs x y
  choose z hz hh using hex
  let c := fun x => (Fintype.card X:ℝ)⁻¹ • ∑ y, z x y
  have hp : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc (x) : ‖c x‖ ≤ D := by
    unfold c
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun y _ => hz x y)).trans_eq
      (by simp))
  have hmem (x y a : X) : z x (y+a) + z y a - z (x+y) a - z x y ∈ W := by
    have ht := (((hh x (y+a)).add (hh y a)).sub (hh (x+y) a)).sub (hh x y)
    rw [show g x + g (y+a) - g (x+(y+a)) + (g y + g a - g (y+a)) -
        (g (x+y) + g a - g (x+y+a)) - (g x + g y - g (x+y)) = 0 from by
      rw [add_assoc x y a];abel] at ht
    apply Rep.mem h ht
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_sub_le (z x (y+a)+z y a) (z (x+y) a),
      norm_add_le (z x (y+a)) (z y a),hz x (y+a),hz y a,hz (x+y) a,hz x y]
  have hmean (x y) : c x + c y - c (x+y) - z x y ∈ W := by
    have he : (∑ a, z x (y+a)) = ∑ a, z x a := Equiv.sum_comp (Equiv.addLeft y) (z x)
    have hw := W.smul_mem (Fintype.card X:ℝ)⁻¹
      (W.sum_mem (t := Finset.univ) fun i _ => hmem x y i)
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      he,Finset.sum_const,Finset.card_univ,smul_sub,smul_sub,smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp.ne'] at hw
    exact hw
  let F := fun x => g x - corrVec U (c x)
  have e (x : X) : Rep U W (c x) (corrVec U (c x)) :=
    ⟨rfl,0,W.zero_mem,by simp [corrVec]⟩
  refine ⟨F,?_,?_⟩
  · intro x
    rw [show g x - F x = corrVec U (c x) by unfold F; abel]
    exact ⟨_,hc x,e x⟩
  intro x y
  have ht := (hh x y).sub (((e x).add (e y)).sub (e (x+y)))
  have he : z x y - (c x+c y-c (x+y)) - 0 ∈ W := by
    rw [sub_zero]; simpa only [neg_sub] using W.neg_mem (hmean x y)
  convert Rep.change h ht he using 1
  unfold F
  abel

private lemma mult [NeZero M] (F : ZMod M → Y r)
    (h : ∀ x y, Rep U W 0 (F x + F y - F (x+y))) (i : ℕ) :
    Rep U W 0 (F i - i • F 1) := by
  induction i with
  | zero => simpa using h 0 0
  | succ i ih =>
    have he := ih.sub (h i 1)
    rw [sub_zero] at he
    rw [Nat.cast_succ,succ_nsmul]
    convert he using 1
    abel

theorem linear_interval (hM : 1 ≤ M) (f : ℕ → ℝ) (hf : f 0 = 0)
    (ha : ∀ i j, i+j ≤ M → IBox n U (f i + f j - f (i+j)))
    (h : Gap U W R) (hR : 32*(2:ℝ)^n ≤ R) :
    ∃ a : Y r, ∀ i, i ≤ M → Small U W (2*(2:ℝ)^n) ((f i,0) - i • a) := by
  let _ : NeZero M := ⟨by omega⟩
  let g : ZMod M → Y r := fun x => (fixEnd f M x.val,0)
  have he (x y : ZMod M) : Small U W (2*(2:ℝ)^n) (g x + g y - g (x+y)) := by
    simp only [g,ZMod.val_add,Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero]
    exact cycle_error hM f hf ha x.val y.val x.val_lt.le y.val_lt
  obtain ⟨F,hF,hd⟩ := cocycle g h (by linarith [show 0 ≤ (2:ℝ)^n by positivity]) he
  refine ⟨F 1 + (f M/M,0),?_⟩
  intro i hi
  have hx : g (i : ZMod M) = (f i,0) - i • (f M/(M:ℝ),0) := by
    have he' : fixEnd f M ((i:ZMod M).val) = fixEnd f M i := by
      rcases hi.eq_or_lt with e|e
      · subst i
        have hp : (M:ℝ) ≠ 0 := by positivity
        rw [ZMod.natCast_self,ZMod.val_zero]
        simp [fixEnd,hf,mul_div_cancel₀ _ hp]
      · rw [ZMod.val_natCast_of_lt e]
    unfold g
    rw [he']
    simp only [fixEnd,Prod.smul_mk,Prod.mk_sub_mk,nsmul_eq_mul,smul_zero,sub_zero]
  obtain ⟨z,hz,hz'⟩ := hF (i:ZMod M)
  have hz'' : Rep U W z (g i - F i) := hz'
  have hm := hz''.add (mult F hd i)
  rw [add_zero,sub_add_sub_cancel,hx] at hm
  refine ⟨z,hz,?_⟩
  rw [smul_add,add_comm (i • F 1),← sub_sub]
  exact hm

#print axioms linear_interval
end Cyclic.Orders.NearFour.Slope
end
