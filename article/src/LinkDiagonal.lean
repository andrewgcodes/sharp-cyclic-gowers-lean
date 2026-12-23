import LinkTest
import ControlPeriodChar
import GowersPrimeDefs

/-! Geometry of the final product of affine diagonals and a character. -/
noncomputable section
open scoped ComplexConjugate
namespace Cyclic.Coord
open Gowers Gowers.Glue
set_option autoImplicit false

lemma Test.mul {H : Type} [AddCommGroup H] {B : ℕ} {f g : H → ℂ}
    (hf : Test B f) (hg : Test B g) :
    Test (B + 2*(B+1)) (fun x => f x * g x) := by
  let F : Bool → H → ℂ := fun b => if b then f else g
  have h : ∀ i, Test B (F i) := by rintro (_|_); exact hg; exact hf
  simpa [F,Fintype.prod_bool,mul_comm] using Test.product F h

variable {p d B : ℕ} [Fact (Nat.Prime p)]

theorem Test.diagonal {F : X p d → ℝ} (hF : TestReal B F) (a : X p d)
    (b : Fin (copiesDiag d) → ZMod p) :
    Test (B + copiesDiag d * (B+1)) (fun x => (diagonalProduct F a b x : ℂ)) := by
  let φ : ZMod p →+ X p d := AddMonoidHom.mk'
    (fun x _ => commonSlope d * x) (fun x y => funext fun _ => mul_add _ _ _)
  let v : Fin (copiesDiag d) → X p d := fun j i => a i + b j
  have h := Test.product (fun j x => (F (v j + φ x) : ℂ))
    (fun j => Test.restrict hF φ (v j))
  have he (x : ZMod p) (j : Fin (copiesDiag d)) :
      v j + φ x = (fun i => a i + (commonSlope d * x + b j)) := by
    ext i
    change a i + b j + commonSlope d * x = _
    rw [add_assoc,add_comm (b j)]
  simpa only [Fintype.card_fin,he,diagonalProduct,Complex.ofReal_prod] using h

theorem diagonal_input : ProductInput (@Test) := by
  refine ⟨@Test.mono,@Test.conj,11,?_⟩
  intro p B _ _ hB F₃ F₂ h₃ h₂ a₃ b₃ a₂ b₂ ξ
  let b := B + 36*(B+1)
  let k := b + 2*(b+1)
  have h3 : Test b (fun x => (diagonalProduct F₃ a₃ b₃ x : ℂ)) :=
    Test.diagonal h₃ a₃ b₃
  have h2 : Test b (fun x => (diagonalProduct F₂ a₂ b₂ x : ℂ)) :=
    (Test.diagonal h₂ a₂ b₂).mono (show B + 2*(B+1) ≤ b by unfold b; omega)
  have hc : Test k (fun x => conj (chi ξ x)) :=
    (Control.Period.chi_test ξ).conj.mono (by unfold k b; omega)
  have hbk : k + 2*(k+1) ≤ B^11 := by
    have hpow : 2^10 ≤ B^10 := Nat.pow_le_pow_left hB _
    have ha := Nat.mul_le_mul_right B hpow
    rw [← pow_succ] at ha
    apply le_trans _ ha
    unfold k b
    omega
  unfold assembled
  simpa only [Complex.ofReal_mul] using (((h3.mul h2).mul hc).mono hbk)

#print axioms diagonal_input
end Cyclic.Coord
