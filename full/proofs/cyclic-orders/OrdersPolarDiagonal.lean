import OrdersPolarMask

/-! The diagonal samples are uniform in the test
vector and the function. In particular, their selection
can follow the fourth-moment averages. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}


variable [Fact (Nat.Prime p)]

lemma masked_joint (f : ZMod p → ℂ) (E : X p r → Prop) (V : X p r → Vec m →ₗ[ℝ] ℝ)
    (u : Vec m) (a : X p r) (b : Fin (copiesDiag r) → ZMod p) :
    Diag.joint (fun _ : Fin r => commonSlope r) (base r f)
      (translates (line a (masked E (fun h => e (-V h u)))) b) =
      𝔼 y, (𝔼 h, avg f h * masked (active E a (fun j => y+b j) (commonSlope r))
        (fun h => e (-(phase V a (fun j => y+b j) (commonSlope r) h u))) h).re := by
  rw [Diag.joint,← Complex.re_expect]
  conv_rhs => rw [expect_comm]
  simp only [base_box]
  simp only [Diag.box,mul_expect,mask_phase]

theorem masked_jensen (hr : 0 < r) (hp : r < p) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (a : Ω → X p r) (b : Ω → Fin (copiesDiag r) → ZMod p),
    ∀ f : ZMod p → ℂ, Bdd f → ∀ (E : X p r → Prop) (V : X p r → Vec m →ₗ[ℝ] ℝ) (u : Vec m),
      ‖𝔼 h, avg f h * masked E (fun h => e (-V h u)) h‖ ^ (2^r * copiesDiag r) ≤
        𝔼 ω, (𝔼 h, avg f h * masked (active E (a ω) (b ω) (commonSlope r))
          (fun h => e (-(phase V (a ω) (b ω) (commonSlope r) h u))) h).re := by
  obtain ⟨Ω,ii,nn,a,v,h⟩ := Diag.uniform hr hp
  refine ⟨Ω × ZMod p,inferInstance,inferInstance,fun z => a z.1,
    fun z j => z.2 + v z.1 j,fun f hf E V u => ?_⟩
  apply (h f hf (masked E (fun h => e (-V h u)))).trans_eq
  conv_rhs => rw [← univ_product_univ,expect_product]
  exact expect_congr rfl fun ω _ => masked_joint f E V u (a ω) (v ω)

#print axioms masked_joint
#print axioms masked_jensen

end Cyclic.Orders.Joint.Polarize
end
