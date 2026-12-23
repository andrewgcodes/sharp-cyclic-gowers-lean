import OrdersPolarSigned

/-! The signed external frequency uses exactly the
original rounded generators. Only the small integer word
is added over the vertices. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open NearFour.Exact (Congruent Tracks)
open NearFour.Exact.Test (turn_add)
open Sharp (eps)
variable {d j : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
open NearFour.Exact.Test (turn_of_cast)
variable {k : ℕ} {i : Fin m} {B : ℝ}
variable (a : X p r) (b : Fin (copiesDiag r) → ZMod p) (c : ZMod p)
    (h : X p r) (z : X p r → Fin k → ℤ)


def wordAt (i : Fin k) := signedSum a b c h (fun z' => z z' i)

lemma rounded_word (u : Vec k) :
    roundedSum u (wordAt a b c h z) = signedSum a b c h (fun x => roundedSum u (z x)) := by
  unfold wordAt roundedSum signedSum
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun i _ => mul_assoc _ _ _

lemma signed_mod [NeZero p] (u : X p r → ℤ) :
    (signedSum a b c h (fun x => (((u x:ZMod p).val):ℤ)) : ZMod p) =
      (signedSum a b c h u : ZMod p) := by
  simp only [signedSum,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma external_word [NeZero p] (u : Vec k) :
    (signedSum a b c h (fun x => ((external p u (z x)).val:ℤ)):ZMod p) =
      external p u (wordAt a b c h z) := by
  unfold external
  rw [signed_mod,rounded_word]

theorem separate_word [NeZero p] (hi : γ i = 1) {ξ : ZMod p}
    (V : X p r → Vec m →ₗ[ℝ] ℝ) (u : Vec k)
    (ht : Tracks γ χ B
      (phase (fun x => withClock i (V x) (external p u (z x))) a b c h) ξ) :
    Tracks γ χ B (phase V a b c h) (ξ - external p u (wordAt a b c h z)) := by
  rw [← external_word]
  exact separate_clock hi V (fun x => external p u (z x)) a b c h ht

#print axioms rounded_word
#print axioms signed_mod
#print axioms external_word
#print axioms separate_word

end Cyclic.Orders.Joint.Polarize
end
