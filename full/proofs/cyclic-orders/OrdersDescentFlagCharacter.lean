import OrdersGowersExactFourRound
import OrdersDescentExactFourStates

/-! An arbitrary additive lift modulo integers on a cyclic domain is
a genuine list of ordinary characters. We may read each centered
representative from any congruent lift of norm below one half. -/
noncomputable section
namespace Cyclic.Orders.Flag.Recover
open NearFour NearFour.Exact
set_option autoImplicit false
variable {k p : ℕ} {f : ZMod p → Vec k}

lemma zero (h : AffineLift f) (i : Fin k) : ∃ b : ℤ, f 0 i = b := by
  simpa using (h 0 0) i

lemma multiple (h : AffineLift f) (i : Fin k) (n : ℕ) :
    ∃ b : ℤ, (n:ℝ)*f 1 i - f n i = b := by
  induction n with
  | zero =>
    obtain ⟨b,hb⟩ := zero h i
    exact ⟨-b,by simp [hb]⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := h n 1 i
    rw [Pi.sub_apply,Pi.add_apply] at hc
    exact ⟨b+c,by rw [Nat.cast_succ,Nat.cast_succ,Int.cast_add,← hb,← hc]; ring⟩

theorem frequencies [NeZero p] (h : AffineLift f) :
    ∃ γ : Fin k → ZMod p, ∀ x, Congruent γ x (f x) := by
  have ht (i : Fin k) : ∃ b : ℤ, (p:ℝ) * f 1 i = b := by
    obtain ⟨b,hb⟩ := multiple h i p
    obtain ⟨c,hc⟩ := zero h i
    rw [ZMod.natCast_self,hc] at hb
    exact ⟨b+c,by rw [Int.cast_add,← hb]; ring⟩
  choose a ha using ht
  refine ⟨fun i => a i,fun x i => ?_⟩
  obtain ⟨b,hb⟩ := multiple h i x.val
  rw [ZMod.natCast_zmod_val] at hb
  obtain ⟨c,hc⟩ := Test.turn_of_cast (d:=a i * (x.val : ℤ)) (a:=(a i:ZMod p)*x) (by simp)
  rw [Int.cast_mul,Int.cast_natCast,← ha, mul_assoc, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (NeZero.ne p))] at hc
  exact ⟨c-b,by rw [Int.cast_sub,← hc,← hb]; ring⟩

lemma small {γ : Fin k → ZMod p} {x : ZMod p} {v w : Vec k}
    (h : Congruent γ x v) (hi : Nil.integral (w-v)) (hw : ‖w‖ < 1/2) :
    Fast.chars γ x = w := by
  have h₀ := Guard.iadd hi (Fast.chars_int h)
  rw [sub_add_sub_cancel] at h₀
  have hc : ‖Fast.chars γ x‖ ≤ 1/2 :=
    Fast.chars_bound _ (by norm_num) (fun _ => center_bound _)
  exact (sub_eq_zero.mp (Nil.integral_small h₀
    ((norm_sub_le _ _).trans_lt (by linarith)))).symm

#print axioms frequencies
end Cyclic.Orders.Flag.Recover
end
