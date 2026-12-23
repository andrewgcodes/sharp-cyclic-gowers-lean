import OrdersPinFreeze

/-! Integrate all viable outputs first. No loss is charged for
the total number of reports or for the number of frequencies. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

open Gowers
open Cyclic.Orders.Flag (avg X der)
variable {p r : ℕ} [NeZero p] {I : Type} [Fintype I]

def integrate (μ : X p r → Law I) (K : X p r → I → ZMod p → ZMod p → ℂ)
    (h : X p r) (a b : ZMod p) :=
  mix (μ h).mass (fun i => K h i a b)

lemma integrate_eq (μ : X p r → Law I) (K : X p r → I → ZMod p → ZMod p → ℂ)
    (f : ZMod p → ℂ) (h : X p r) :
    (𝔼 a, 𝔼 b, avg f (Fin.cons (a-b) h : X p (r+1)) * integrate μ K h a b).re =
    (μ h).avg (fun i => (𝔼 a, 𝔼 b, avg f (Fin.cons (a-b) h : X p (r+1)) * K h i a b).re) := by
  have he (a b : ZMod p) :
      avg f (Fin.cons (a-b) h : X p (r+1)) * integrate μ K h a b =
        ∑ i, ((μ h).mass i:ℂ) * (avg f (Fin.cons (a-b) h : X p (r+1)) * K h i a b) := by
    rw [integrate,mix,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [he,expect_sum_comm,← mul_expect,Complex.re_sum,Complex.re_ofReal_mul,Law.avg]

theorem select {μ : X p r → Law I} {K : X p r → I → ZMod p → ZMod p → ℂ}
    {f : ZMod p → ℂ} (E : X p r → I → Prop) {σ δ : ℝ} (hδ : 0 ≤ δ)
    (hσ : σ ≤ 𝔼 h, (μ h).probability (E h))
    (hK : ∀ h i, 0 < (μ h).mass i →
      (if E h i then δ else 0) ≤
        (𝔼 a, 𝔼 b, avg f (Fin.cons (a-b) h : X p (r+1)) * K h i a b).re) :
    ∃ b, σ * δ ≤ ‖𝔼 u, avg f u * test (integrate μ K) b u‖ := by
  apply freeze
  apply (mul_le_mul_of_nonneg_right hσ hδ).trans
  rw [expect_mul]
  refine expect_le_expect fun h _ => ?_
  rw [integrate_eq,Law.probability,← Law.avg_mul]
  exact (μ h).avg_mono fun i hi => by simpa only [ite_mul,one_mul,zero_mul] using hK h i hi

end Cyclic.Orders.Joint.Pin
end
