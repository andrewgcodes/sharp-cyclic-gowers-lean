import OrdersCoefficientsRelativeDefs
import OrdersFibreExactFour

/-! No lower bound is imposed on the density of a subevent. Its
actual ambient probability appears in the fourth-power estimate. -/
noncomputable section
namespace Cyclic.Orders.Relative
open Finset Gowers NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p n d : ℕ} [NeZero p]
variable {f : ZMod p → ℂ} {P : Finset (ZMod p)} {U : Fin d → ZMod p}
  {D : ZMod p × ZMod p → Prop} {ξ : ZMod p × ZMod p → ZMod p}

theorem row_heredity {T : ZMod p → Prop} {g : ZMod p → ZMod p}
    {k l : ℕ} {w : ZMod p → ℝ} (hf : Bdd f) (h : RowMass n T f g P)
    (hw : Kernel U k l w) (hP : ∀ a ∈ P, InBox U k a) :
    Every n T g (InBox U l) := by
  intro E hE
  have ht := h.test hE w hw.fourier (fun a ha => hw.high a (hP a ha))
  rw [Complex.re_expect] at ht
  simp only [Complex.re_ofReal_mul] at ht
  have ht' : Cube.pr E * eps n / 2 ≤ 𝔼 t, w t * Gowers.U 2 (graphPhase E g t) := by
    rw [mul_div_assoc,mul_comm]
    exact ht.trans (expect_le_expect fun t _ =>
      mul_le_mul_of_nonneg_left (Spectral.test_to_U hf E g t) (hw.pos t).le)
  have hp : 0 ≤ Cube.pr E := by
    rw [pr_expect]
    exact expect_nonneg fun _ _ => by split <;> norm_num
  have hn := eps_pos n
  exact (pow_le_pow_left₀ (by positivity) ht' _).trans
    ((Spectral.fourth w _ (fun t => (hw.pos t).le) hw.mean).trans
      (Spectral.weighted_four hw E g))

theorem packet_heredity (hn : 2 ≤ n) (hd : d ≤ 2^n) (hf : Bdd f)
    (hP : ∀ h ∈ P, InBox U n h)
    (h : ∀ z, D z → eps n ≤ ∑ a ∈ P, ‖hat (delta z.1 (delta z.2 f)) (ξ z+a)‖^2) :
    Hereditary n D ξ (InBox U (25*n)) := by
  have hw := ProductKernel.good_kernel hn hd U
  constructor
  · intro b
    exact row_heredity (delta_unit hf b) (fun a ha => h (a,b) ha) hw hP
  · intro a
    apply row_heredity (delta_unit hf a) _ hw hP
    intro b hb
    rw [delta_comm f b a]
    exact h (a,b) hb

#print axioms row_heredity
#print axioms packet_heredity
end Cyclic.Orders.Relative
end
