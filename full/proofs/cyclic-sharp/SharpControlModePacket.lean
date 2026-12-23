import SharpControlMode
import SharpLinkPacket

/-! The sparse kernel model and the Haar test, using the dimensions
and individual restricted ranks in the selected packet. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.Packet
open Coord Module MeasureTheory Transfer
open Regular (Readout observe pointPair)
open scoped ComplexConjugate
set_option autoImplicit false
variable {d N D : ℕ} {G : Model d} {χ : Z (count G 3)} {f : Readout G}
  {U : Cyclic.Sharp.Split (M G χ)} (p : Packet G f χ U N)
  {Tf : Submodule ℚ (VecQ (count G 1))} {η : ℝ}

def kernelAt (Tf : Submodule ℚ (VecQ (count G 1))) :=
  SparseChart.K G χ p.origin p.span (realSpace Tf)

theorem kernel_model (ht : Tf ≤ (Mrat G χ).ker) (hd : Nil.codim Tf ≤ D)
    (hb : ∀ x ∈ Tf, ∀ l ∈ p.span, ∀ y, form G l x y = 0)
    (ho : ∀ x ∈ Tf, ∀ y, obstructionRat G χ p.origin x y = 0) :
    KernelModel G (p.kernelAt Tf) (8*(N+1)^2 + 3*D) :=
  SparseChart.of_rank G χ p.origin p.basis U p.active p.size p.ranks p.contains ht hd hb ho

theorem haar_test (ht : Tf ≤ (Mrat G χ).ker) (hd : Nil.codim Tf ≤ D)
    (hb : ∀ x ∈ Tf, ∀ l ∈ p.span, ∀ y, form G l x y = 0)
    (ho : ∀ x ∈ Tf, ∀ y, obstructionRat G χ p.origin x y = 0)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hη : 0 < η)
    (J : G.Space → ℂ) (hJ : Measurable J) (hu : ∀ x, ‖J x‖ ≤ 1)
    (hi : constantAlong G (p.kernelAt Tf) J)
    (hc : η ≤ ‖∫ x, f x * conj (J x) ∂G.haar‖) :
    ∃ Ψ : Readout G, (∀ x, ‖Ψ x‖ ≤ 1) ∧
      (observe G Ψ).Cover (8*(N+1)^2+3*D) ∧ η/4 ≤ ‖pointPair G f Ψ‖ :=
  (p.kernel_model ht hd hb ho).haar_test f hf hη J hJ hu hi hc

#print axioms kernel_model
#print axioms haar_test
end Cyclic.Sharp.Vertical.Packet
