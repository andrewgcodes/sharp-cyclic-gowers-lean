import OrdersPolarWordBounds

/-! Count the signed external words by their
actual vertex values. The logarithm loses only the number
of translated vertices, independently of the word length. -/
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


theorem word_count (a : X p r) (b : Fin (copiesDiag r) → ZMod p)
    (c : ZMod p) {A : Finset (Fin k → ℤ)} (z : X p r → Fin k → ℤ)
    (hz : ∀ x, z x ∈ A) (hA : A.card ≤ 2^n) :
    (Cube.values (fun h => wordAt a b c h z)).card ≤ 2^(n*(2^r*copiesDiag r)) := by
  let G := Fin (copiesDiag r) → Word r → ↥A
  let φ (g : G) (i : Fin k) := ∑ j, ∑ w : Word r, (-1:ℤ)^w.card * (g j w).val i
  let u (h : X p r) : G := fun j w => ⟨_,hz (node a b c h j w)⟩
  let _ : DecidableEq (Fin k → ℤ) := fun x y => Classical.propDecidable (x = y)
  have hs : Cube.values (fun h => wordAt a b c h z) ⊆ univ.image φ := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem φ (mem_univ (u x))
  refine ((card_le_card hs).trans card_image_le).trans ?_
  rw [card_univ]
  have hG : Fintype.card G = (A.card^(2^r))^(copiesDiag r) := by
    simp only [G,Word,Fintype.card_fun,Fintype.card_coe,Fintype.card_finset,Fintype.card_fin]
  rw [hG,← pow_mul,pow_mul 2 n]
  exact Nat.pow_le_pow_left hA _

theorem word_count_three (a : X p 3) (b : Fin (copiesDiag 3) → ZMod p)
    (c : ZMod p) {A : Finset (Fin k → ℤ)} (z : X p 3 → Fin k → ℤ)
    (hz : ∀ x, z x ∈ A) (hA : A.card ≤ 2^n) :
    (Cube.values (fun h => wordAt a b c h z)).card ≤ 2^(n*288) :=
  word_count a b c z hz hA

#print axioms word_count
#print axioms word_count_three

end Cyclic.Orders.Joint.Polarize
end
