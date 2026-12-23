import OrdersPolarAlphabet

/-! Specialize the signed word and its bounds to
the table in the original exact triple representation.
No new external generators are used. -/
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
variable [NeZero p] {n : ℕ}


open Response (Sheet Point toSteps)

def outerWord (S : Sheet p) (a : X p 3) (b : Fin (copiesDiag 3) → ZMod p)
    (c : ZMod p) (h : X p 3) := wordAt a b c h (S.word ∘ (toSteps p).symm)

theorem outer_bounds {S : Sheet p} {D : Point (ZMod p) → Prop} {l q t : ℕ}
    (hs : S.Bounded D n l q t) (a : X p 3) (b : Fin (copiesDiag 3) → ZMod p)
    (c : ZMod p) :
    (∀ h j, (outerWord S a b c h j).natAbs ≤ 2^(n+9)) ∧
    (Cube.values (outerWord S a b c)).card ≤ 2^(n^2*288) := by
  refine ⟨fun h => price_three a b c h (S.word ∘ (toSteps p).symm) (fun _ => hs.side _),?_⟩
  exact word_count_three a b c (S.word ∘ (toSteps p).symm) (fun x => Cube.value_mem S.word _)
    hs.alphabet

set_option maxRecDepth 8192 in
theorem outer_track {S : Sheet p} {ξ : ZMod p} (hi : γ i = 1)
    (V : Point (ZMod p) → Vec m →ₗ[ℝ] ℝ)
    (a : X p 3) (b : Fin (copiesDiag 3) → ZMod p) (c : ZMod p) (h : X p 3)
    (ht : Tracks γ χ B (phase (fun x => withClock i (V ((toSteps p).symm x))
      (S.outside ((toSteps p).symm x))) a b c h) ξ) :
    Tracks γ χ B (phase (V ∘ (toSteps p).symm) a b c h)
      (ξ - external p (S.ratio • S.V) (outerWord S a b c h)) :=
  separate_word a b c h (S.word ∘ (toSteps p).symm) hi (V ∘ (toSteps p).symm) (S.ratio • S.V) ht

#print axioms outer_bounds
#print axioms outer_track

end Cyclic.Orders.Joint.Polarize
end
