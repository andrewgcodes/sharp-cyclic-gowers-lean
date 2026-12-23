import OrdersPolarInteger

/-! The external coefficient after averaging is
the signed sum of the old coefficients at exactly the
translated vertices of the mask. -/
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


def node (a : X p r) (b : Fin (copiesDiag r) → ZMod p) (c : ZMod p)
    (h : X p r) (j : Fin (copiesDiag r)) (w : Word r) : X p r :=
  fun i => a i + vertex (fun l => c*h l) (b j) w

def signedSum (a : X p r) (b : Fin (copiesDiag r) → ZMod p) (c : ZMod p)
    (h : X p r) (u : X p r → ℤ) :=
  ∑ j, ∑ w : Word r, (-1:ℤ)^w.card * u (node a b c h j w)

lemma phase_clock (i : Fin m) (V : X p r → Vec m →ₗ[ℝ] ℝ)
    (κ : X p r → ZMod p) (a : X p r) (b : Fin (copiesDiag r) → ZMod p)
    (c : ZMod p) (h : X p r) (l : Vec m) :
    phase (fun z => withClock i (V z) (κ z)) a b c h l =
      phase V a b c h l + (signedSum a b c h (fun z => ((κ z).val:ℤ)):ℝ)*l i := by
  simp only [phase,withClock,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.proj_apply,smul_eq_mul,signedSum,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    mul_add,sum_add_distrib,sum_mul,mul_assoc]
  rfl

theorem separate_clock [NeZero p] (hi : γ i = 1) {ξ : ZMod p}
    (V : X p r → Vec m →ₗ[ℝ] ℝ) (κ : X p r → ZMod p)
    (a : X p r) (b : Fin (copiesDiag r) → ZMod p) (c : ZMod p) (h : X p r)
    (ht : Tracks γ χ B (phase (fun z => withClock i (V z) (κ z)) a b c h) ξ) :
    Tracks γ χ B (phase V a b c h)
      (ξ - (signedSum a b c h (fun z => ((κ z).val:ℤ)):ZMod p)) :=
  restore_int hi _ (phase_clock i V κ a b c h) ht

#print axioms phase_clock
#print axioms separate_clock

end Cyclic.Orders.Joint.Polarize
end
