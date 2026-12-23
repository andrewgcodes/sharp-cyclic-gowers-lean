import OrdersArityOverlap

/-! Average over the label tuples and reports
before freezing a single endpoint. Both the Fourier gain
and the approximation error are averaged, so individual
endpoints need not meet a pointwise error threshold. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n m b C K : ℕ}
variable {r p : ℕ} [NeZero p] {I : Type} [Fintype I]


def reportMass (f : ZMod p → ℂ) (μ : X p r → Law I) (V : X p r → I → ZMod p → ℂ) :=
  𝔼 h, (μ h).avg (fun i => sharedMass (der f h) (V h i))

def pairTest (μ : X p r → Law I) (V : X p r → I → ZMod p → ℂ) :=
  Pin.test (Pin.integrate μ (fun h i => paired (V h i)))

theorem integrated (f : ZMod p → ℂ) (μ : X p r → Law I) (V : X p r → I → ZMod p → ℂ) :
    (𝔼 b, (𝔼 u, avg f u * pairTest μ V b u).re) = reportMass f μ V := by
  rw [pairTest,← Complex.re_expect,← Pin.rearrange,Complex.re_expect]
  unfold reportMass
  refine expect_congr rfl fun h _ => ?_
  rw [Pin.integrate_eq]
  simp only [paired_overlap]

theorem mean_freeze {f : ZMod p → ℂ} (hf : Bdd f)
    (μ : X p r → Law I) (V : X p r → I → ZMod p → ℂ) (g : ZMod p → X p (r+1) → ℂ)
    {η ε : ℝ} (hm : η ≤ reportMass f μ V)
    (he : (𝔼 b, 𝔼 u, ‖pairTest μ V b u - g b u‖) ≤ ε) :
    ∃ b, η - ε ≤ ‖𝔼 u, avg f u * g b u‖ := by
  have hb (b : ZMod p) :
      (𝔼 u, avg f u * pairTest μ V b u).re - (𝔼 u, ‖pairTest μ V b u - g b u‖) ≤
        ‖𝔼 u, avg f u * g b u‖ :=
    Pin.taper hf _ _ (Complex.re_le_norm _) le_rfl
  rw [← integrated] at hm
  have hh := sub_le_sub hm he
  rw [← expect_sub_distrib] at hh
  obtain ⟨b,_,h⟩ := exists_le_of_le_expect univ_nonempty (hh.trans
    (expect_le_expect fun b _ => hb b))
  exact ⟨b,h⟩

#print axioms integrated
#print axioms mean_freeze

end Cyclic.Orders.Joint.Arity
end
