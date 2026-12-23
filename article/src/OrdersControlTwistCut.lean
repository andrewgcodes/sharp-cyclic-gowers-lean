import OrdersControlTwistPhase

/-!
# A single matrix for all translates

Evaluate the negative of the central character on the commutator of
two column lifts. Its matrix is integral, with the sign chosen for the
right lattice convention. Its radical makes every commutator against
the original columns land in the real kernel of the character.
-/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (Z)
open Sharp.Vertical Module
open scoped Matrix
set_option autoImplicit false
variable {d r m : ℕ} {G : Model d} {U N : Submodule ℚ (VecQ d)}

namespace Slice

def lifted (u : Columns G U m) (x : Vec m) := G.exp (extendQ u.φ x)

lemma log_lifted (u : Columns G U m) (x : Vec m) : G.log (lifted u x) ∈ realSpace U := by
  rw [lifted,G.log_exp];exact u.mem_real _

lemma lifted_axis (u : Columns G U m) (i : Fin m) : integral (lifted u (axis i 1)) :=
  u.lattice _ (integral_unit i)

lemma comm_rev (x y : Vec d) : G.comm y x = G.inv (G.comm x y) := by
  rw [Model.comm,Model.comm,G.inv_prod (G.mul x y),G.inv_inv]

end Slice

namespace Frame
open Slice
variable (A : Frame G N r) (χ : Z r) (u : Columns G U m)
  (hU : G.CommInto U U N)
  (C : Form m) (he : ∀ x y, C x y = -A.βReal χ (G.log (G.comm (lifted u x) (lifted u y))))

include he in
lemma skew (x y : Vec m) : C y x = -C x y := by
  rw [he,he,comm_rev,G.log_inv,map_neg]

include he hU in
lemma integer_matrix (F : G.Readout) (hne : ∃ z, A.mode F χ z ≠ 0) :
    ∃ M : Sharp.Twist.IMat m, ∀ i j, (M i j:ℝ) = C (axis i 1) (axis j 1) := by
  have hint (i j : Fin m) : ∃ n : ℤ, (n:ℝ) = C (axis i 1) (axis j 1) := by
    obtain ⟨b,hb⟩ := A.central_integer χ F hne
      (hU _ (lifted u (axis j 1)) (log_lifted u (axis i 1)) (log_lifted u (axis j 1)))
      (Slice.comm_integral (lifted_axis u i) (lifted_axis u j))
    exact ⟨-b,by rw [he,hb,Int.cast_neg]⟩
  choose M hM using hint
  exact ⟨Matrix.of M,hM⟩

include he hU in
theorem cut_comm {M : Sharp.Twist.IMat m} (hM : ∀ i j, (M i j:ℝ) = C (axis i 1) (axis j 1)) :
    G.CommInto (Slice.cut u M) U (A.ker χ) := by
  intro x y hx hy
  have hx' := realSpace_mono (cut_le u M) hx
  refine (A.mem_ker_real χ _).mpr ⟨hU x y hx' hy,?_⟩
  have ht := cut_radical hM u hx (extendQ u.retract (G.log y))
  rw [A.skew χ u C he,he,lifted,lifted,represent u hx',represent u hy,
    G.exp_log,G.exp_log,neg_neg] at ht
  exact ht

include he in
lemma twist_matrix {M : Sharp.Twist.IMat m} (hM : ∀ i j, (M i j:ℝ) = C (axis i 1) (axis j 1))
    (n : Z m) (x : Vec m) :
    Sharp.Twist.dot (M *ᵥ n) x =
      C x (Sharp.Twist.castZ n)/2 - C (Sharp.Twist.castZ n) x/2 := by
  rw [mat_dot hM,A.skew χ u C he x (Sharp.Twist.castZ n)]
  ring

#print axioms integer_matrix
#print axioms cut_comm
#print axioms twist_matrix
end Frame
end Cyclic.Orders.Nil
