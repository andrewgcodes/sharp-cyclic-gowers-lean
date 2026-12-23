import OrdersRebaseRetain

/-! An original clock has spacing one over the modulus.
Thus on small moduli a bounded weight needs no further
regularity condition to give a common guard. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rebase
open Finset
open NearFour (Vec AffineLift)
open Nil (integral)
open scoped Classical BigOperators
set_option autoImplicit false
variable {b r s : ℕ} {R : Fin r → Vec b} {a x y : Vec r} {c u v : Vec b} {B : ℝ}
open Shear (CubicForm QuadraticForm GuardedPair Based value)
open Gowers
open NearFour (blockIndex)
variable {N p n C P : ℕ} [NeZero N] {X : ZMod p → Vec r} {Y : ZMod p → Vec s} {w : ZMod p → ℂ}
open Sharp (eps)


theorem single_gap {x y : ZMod N} {d : Vec 1}
    (hi : integral (singleTime y-singleTime x-d)) (hd : (N:ℝ)*‖d‖ < 1) :
    x = y ∧ d = 0 := by
  obtain ⟨m,hm⟩ := hi 0
  change time y - time x - d 0 = (m:ℝ) at hm
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have he : (N:ℝ)*d 0 = ((y.val - (x.val:ℤ) - N*m : ℤ) : ℝ) := by
    rw [show d 0 = time y - time x - m by linarith]
    unfold time
    push_cast
    field_simp
  have hb : |(N:ℝ)*d 0| < 1 := by
    rw [abs_mul,abs_of_pos hN]
    exact (mul_le_mul_of_nonneg_left (Nil.abs_coord_le _ _) hN.le).trans_lt hd
  rw [he] at hb
  have hz : |(y.val - (x.val:ℤ) - N*m : ℤ)| < 1 := by exact_mod_cast hb
  have hz' : (y.val - (x.val:ℤ) - N*m : ℤ) = 0 := by
    obtain ⟨_,_⟩ := abs_lt.mp hz
    omega
  rw [hz',Int.cast_zero] at he
  have hd₀ := (mul_eq_zero.mp he).resolve_left hN.ne'
  rw [hd₀,sub_zero] at hm
  obtain ⟨hx,hx'⟩ := time_range x
  obtain ⟨hy,hy'⟩ := time_range y
  have ha : (-1:ℤ) < m := by exact_mod_cast (by linarith : (-1:ℝ) < m)
  have hc : m < 1 := by exact_mod_cast (by linarith : (m:ℝ) < 1)
  rw [show m = 0 by omega,mul_zero,sub_zero] at hz'
  refine ⟨ZMod.val_injective N (by omega),?_⟩
  funext j
  rw [Subsingleton.elim j (0 : Fin 1)]
  exact hd₀

theorem single_guard (hB : 2*(N:ℝ) ≤ B) {f : ZMod N → ℂ} (hf : Bdd f)
    (x y : ZMod N) :
    Shear.PairGuard B (singleTime x) (singleTime y) (singleTime x) (singleTime y) (f x) (f y) := by
  refine ⟨hf x,hf y,?_⟩
  intro z w hz hw
  by_cases h : 1 ≤ (N:ℝ)*max ‖z‖ ‖w‖
  · have ht : 2 ≤ B*max ‖z‖ ‖w‖ := by
      have hh := mul_le_mul_of_nonneg_right hB (le_max_of_le_left (norm_nonneg z) :
        0 ≤ max ‖z‖ ‖w‖)
      linarith
    exact ⟨(norm_sub_le _ _).trans ((add_le_add (hf y) (hf x)).trans (by linarith)),
      Or.inr ((hf x).trans (by linarith))⟩
  have hs := lt_of_not_ge h
  obtain ⟨rfl,rfl⟩ := single_gap hz
    ((mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)).trans_lt hs)
  have hw' := (single_gap hw
    ((mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)).trans_lt hs)).2
  simp [hw']

#print axioms single_gap
#print axioms single_guard

end Cyclic.Orders.Joint.Rebase
end
