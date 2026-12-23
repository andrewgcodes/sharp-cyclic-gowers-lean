import SharpNetworkModeJoint
import SharpNetworkModeRank
import SharpNetworkModeLift
import SharpNetworkModeCube

/-! # Twisted-edge estimates for vertical Fourier modes

The input functions are the actual Fourier coefficients of a bounded
continuous readout on the ordered model. The rank is computed on the
rational kernel of its horizontal action. -/

noncomputable section
namespace Cyclic.Sharp.Vertical.Mode
open MeasureTheory Coord Finset
open scoped Matrix ComplexConjugate Classical BigOperators
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))

theorem edge_bound :
    ∃ C : ℕ, ∀ {d n : ℕ} (G : Model d) (χ : Z (count G 3)) (U : Split (M G χ))
      {f : G.Space → ℂ}, Continuous f → (∀ x, ‖f x‖ ≤ 1) → 2 ≤ n →
      ∀ (u : Twist.Corner4 → Act G χ) (l : Twist.Corner4 → Label G),
      Twist.affine4 l → ∀ i : Fin 4,
      C*n < Nil.rankOn (Mrat G χ).ker (form G (rat (l ∅ - l {i}))) →
      ‖Twist.mean4 (fun w => Fmode G f χ U (u w) (l w))‖ ≤
        eps n * Twist.majorant (fun w => Fmode G f χ U (u w) (l w)) := by
  obtain ⟨C,hC⟩ := Twist.edge_bound
  refine ⟨C,?_⟩
  intro d n G χ U f hf hb hn u l hl i h
  exact hC hn (joint G χ U hf hb u l hl) i ((rank_diff G χ U _ _).symm ▸ h)

#print axioms edge_bound
#print axioms cube_cancel
#print axioms coverCube_split
#print axioms rank_diff
#print axioms joint

end Cyclic.Sharp.Vertical.Mode
end
