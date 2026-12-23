import OrdersFibreClose

/-! A reciprocal-moderate colour class controls a whole approximately
additive row. All rows of the same alphabet budget use the same
integer denominator, including rows with zero error radius. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

open Cube (defect values)
open Short.Lift (hit)
variable {P : Fin k → V} {F : H → V} {a s : ℕ}

def times (n j : ℕ) := n+j*(2*n+3)

lemma dil_close (hB : Short.Lift.Stable B) (hf : ∀ x y, Close B P n (defect F x y))
    (ha : a < 2^j) (x : H) : Close B P (times n j) (dil a F x) := by
  induction j generalizing a with
  | zero =>
    have h : a = 0 := by rw [pow_zero] at ha; omega
    rw [h,dil,zero_smul,zero_smul,zero_sub,times,zero_mul,add_zero]
    simpa [defect] using (hf 0 0).neg
  | succ j ih =>
    let v := a / 2
    rw [pow_succ] at ha
    have hi := ih (a := v) (by unfold v; omega)
    have hh := (hi.multiple hB (show 2 ≤ 2^1 by decide)).add (hf (v • x) (v • x))
    rw [← dil_double] at hh
    rcases (show a = 2*v ∨ a = 2*v + 1 by unfold v; omega) with h|h
    · rw [h]
      exact hh.mono (by unfold times; rw [Nat.succ_mul j]; omega)
    · rw [h,dil_succ]
      exact (hh.add (hf _ _)).mono (by unfold times; rw [Nat.succ_mul j]; omega)

def hitCost (n t j : ℕ) := times n j + (n + (t+t) + 1) + 1 + j
def atomCost (n t j : ℕ) := n + j + (hitCost n t j + hitCost n t j + 1) + 1

lemma hit_close (hB : Short.Lift.Stable B) (hf : ∀ x y, Close B P n (defect F x y))
    {S : H → Prop} (he : ∀ u v, S u → S v → B.near (t+t) (F u - F v))
    (ha : a < 2^j) {u : H} (hu : hit S a.divisors u) :
    Close B P (hitCost n t j) (a • F u) := by
  obtain ⟨d,hd,x,y,hx,hy,hu⟩ := hu
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hd' : d < 2^j := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    hdvd).trans_lt ha
  have hxy := (hf (d • u) y).add (Close.of_near (he x y hx hy))
  have he' : defect F (d • u) y + (F x - F y) = F (d • u) := by
    rw [defect,hu,sub_add_cancel]; abel
  rw [he'] at hxy
  have h := ((dil_close hB hf hd' u).add hxy).multiple hB ((Nat.div_le_self a d).trans ha.le)
  rw [dil,sub_add_cancel,← mul_smul,Nat.div_mul_cancel hdvd] at h
  exact h

variable [Fintype H]
theorem atom (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (hB : Short.Lift.Stable B) (hf : ∀ x y, Close B P n (defect F x y))
    (_hs : 2 ≤ s) (ha : a < 2^(s^50)) (hap : a < p)
    (hdiv : 2 * (((2:ℝ)^s)^360385)^2 < a.divisors.card)
    (v : H → V) (hv : cnt v ≤ 2^s) (he : ∀ x, B.near t (F x - v x)) (x : H) :
    Close B P (atomCost n t (s^50)) (a • F x) := by
  obtain ⟨S,y,hS,_,hy⟩ := large_atom v hv
  have hsize : Counting.size H ≤ ((2:ℝ)^s)^360385 * Counting.num (· ∈ S) := by
    have h₀ : (Fintype.card H:ℝ) ≤ 2^s*(S.card:ℝ) := by exact_mod_cast hS
    have h₁ : (2:ℝ)^s ≤ (2^s)^360385 :=
      le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
    have heq : Counting.num (· ∈ S) = S.card := by
      unfold Counting.num
      congr 2
      ext; simp
    rw [heq]
    exact h₀.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))
  have hnear (u v' : H) (h : u ∈ S) (h' : v' ∈ S) :
      B.near (t+t) (F u - F v') := by
    have hu := B.minus (he u) (he v')
    rwa [hy u h,hy v' h',sub_sub_sub_cancel_right] at hu
  obtain ⟨u,w,rfl,hu,hw⟩ := Short.Lift.difference_rep hp hann hap (· ∈ S)
    hsize (by positivity) hdiv x
  have h := ((hf (u-w) w).multiple hB ha.le).add
    ((hit_close hB hf hnear ha hu).sub (hit_close hB hf hnear ha hw))
  rw [← smul_sub,← smul_add,defect,sub_add_cancel] at h
  rw [show F (u - w) + F w - F u + (F u - F w) = F (u-w) by abel] at h
  exact h

lemma atom_growth {u v w : ℕ → ℕ} (hu : Growth u) (hv : Growth v) (hw : Growth w) :
    Growth (fun n => atomCost (u n) (v n) (w n)) := by
  have h₁ := Growth.const 1
  have h₂ := hu.add (hw.mul (((Growth.const 2).mul hu).add (Growth.const 3)))
  have h₃ := ((h₂.add ((hu.add (hv.add hv)).add h₁)).add h₁).add hw
  exact ((hu.add hw).add ((h₃.add h₃).add h₁)).add h₁

#print axioms atom
end Coarse
end Cyclic.Orders.Agreement
end
