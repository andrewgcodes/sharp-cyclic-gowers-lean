import OrdersRectifyLong

/-! On the cycle the carry of the endpoint is an exact cocycle.
It accounts for the wrap without any division in the target. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}

variable [NeZero M]

def wrap (x y : ZMod M) := (x.val+y.val)/M

lemma parts (x y : ZMod M) :
    (x+y).val + M*wrap x y = x.val+y.val := by
  rw [ZMod.val_add,wrap,Nat.mod_add_div]

lemma wrap_cocycle (x y z : ZMod M) :
    wrap x (y+z) + wrap y z = wrap (x+y) z + wrap x y := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne M))
  rw [mul_add,mul_add]
  have h := parts x (y+z)
  rw [← add_assoc] at h
  have h₁ := parts y z
  have h₂ := parts (x+y) z
  have h₃ := parts x y
  omega

def fold (f : ℕ → G) (x y : ZMod M) :=
  f x.val + f y.val - f (x+y).val - wrap x y • f M

lemma cocycle (f : ℕ → G) (x y z : ZMod M) :
    fold f x (y+z) + fold f y z - fold f (x+y) z - fold f x y = 0 := by
  have h := congrArg (fun n : ℕ => n • f M) (wrap_cocycle x y z)
  rw [add_smul,add_smul] at h
  unfold fold
  rw [add_assoc x y z]
  convert sub_eq_zero.mpr h.symm using 1
  abel

omit [NormedSpace ℝ E] in
lemma fold_small (f : ℕ → G) (_hf : f 0 = 0)
    (h : ∀ i j : ℕ, i+j ≤ M → Close π R (f i+f j-f (i+j)))
    (x y : ZMod M) : Close π (R+R) (fold f x y) := by
  have hx := x.val_lt
  have hy := y.val_lt
  unfold fold wrap
  by_cases hxy : x.val+y.val < M
  · rw [ZMod.val_add_of_lt hxy,Nat.div_eq_of_lt hxy,zero_smul,sub_zero]
    obtain ⟨v,hv,_⟩ := h 0 0 (by omega)
    exact (h _ _ hxy.le).mono (le_add_of_nonneg_right ((norm_nonneg v).trans hv))
  have hw : (x.val+y.val)/M = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using le_of_not_gt hxy
    omega
  rw [ZMod.val_add_of_le (by omega),hw,one_smul]
  have h₁ := h y.val (M-y.val) (by omega)
  have h₂ := h (M-y.val) (x.val+y.val-M) (by omega)
  rw [show y.val+(M-y.val)=M by omega] at h₁
  rw [show M-y.val+(x.val+y.val-M)=x.val by omega] at h₂
  convert sub h₁ h₂ using 1
  abel

#print axioms fold_small
end Cyclic.Orders.Joint.Rectify
end
