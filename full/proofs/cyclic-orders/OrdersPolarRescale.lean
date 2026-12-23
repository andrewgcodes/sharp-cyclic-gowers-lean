import OrdersPolarDefects

/-! The rescaled translate has the original
character on the whole group. Only a constant factor is
paid in its height and joint defect budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour (Lifts Regular defect)
open NearFour.Exact.Test (turn_of_cast)
variable {d n : ℕ} {Z : ZMod p → Vec d}


variable [Fact (Nat.Prime p)]

lemma undo_slope (hp : 3 < p) : (-6:ZMod p) * commonSlope 3 = 1 := by
  have h : (6:ZMod p) ≠ 0 := by
    simpa only [show Nat.factorial 3 = 6 from rfl,Nat.cast_ofNat] using factorial_ne hp
  rw [commonSlope,show Nat.factorial 3 = 6 from rfl,Nat.cast_ofNat,neg_mul_neg,mul_inv_cancel₀ h]

lemma lifted_character (hp : 3 < p) (b : ZMod p) {i : Fin d} {u : ZMod p}
    (hZ : ∀ x, ∃ a : ℤ, Z x i = ((u*x).val:ℝ)/p + a) (x : ZMod p) :
    ∃ a : ℤ, liftedStep Z b (commonSlope 3) x i = ((u*x).val:ℝ)/p + a := by
  let y := b + commonSlope 3*x
  obtain ⟨e,he⟩ := hZ y
  obtain ⟨g,hg⟩ := hZ b
  let k : ℤ := -6 * (((u*y).val:ℤ) - ((u*b).val:ℤ))
  have hk : (k:ZMod p) = u*x := by
    simp only [k,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_sub,
      Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [← mul_sub,show y-b=commonSlope 3*x from add_sub_cancel_left _ _,
      mul_left_comm,← mul_assoc (-6:ZMod p),undo_slope hp,one_mul]
  obtain ⟨a,ha⟩ := turn_of_cast hk
  refine ⟨a+(-6)*(e-g),?_⟩
  change (-6:ℝ) * (Z y i - Z b i) = _
  rw [he,hg,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_sub,← ha]
  simp only [k,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_sub,Int.cast_natCast]
  ring

theorem lifted_positions (hp : 3 < p) (hz : Lifts n Z) (b : ZMod p) :
    Lifts (2*n+4) (liftedStep Z b (commonSlope 3)) := by
  refine ⟨hz.size.trans (by omega),fun x i =>
    (lifted_bound hz b _ x i).trans (pow_le_pow_right₀ (by norm_num) (by omega)),?_,?_⟩
  · intro i
    obtain ⟨u,hu⟩ := hz.character i
    exact ⟨u,lifted_character hp b hu⟩
  intro _
  exact (lifted_regular hz.regular b _).trans (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms undo_slope
#print axioms lifted_character
#print axioms lifted_positions

end Cyclic.Orders.Joint.Polarize
end
