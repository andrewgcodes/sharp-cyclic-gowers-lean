import OrdersBracketFlagCauchy

/-! The sampling law of the diagonal and its translates depends on
the arity and prime only. In particular, the inequality may be averaged
against any extra parameters before freezing this sample. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r l m : ℕ}

namespace Diag

variable [Fact (Nat.Prime p)]

theorem decompose (f : ZMod p → ℂ) (g : X p r → ℂ) :
    (𝔼 h, avg f h * g h) = 𝔼 a : X p r, 𝔼 y, avg f (fun i => a i+y) * line a g y := by
  rw [expect_comm (f := fun a : X p r => fun y => avg f (fun i => a i+y) * line a g y)]
  have he (y : ZMod p) :
      (𝔼 a : X p r, avg f (fun i => a i+y) * line a g y) = 𝔼 h, avg f h * g h :=
    Fintype.expect_equiv (Equiv.addRight (fun _ : Fin r => y)) _ _ (fun _ => rfl)
  simp only [he,Fintype.expect_const]

theorem uniform (hr : 0 < r) (hp : r < p) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (a : Ω → X p r) (v : Ω → Fin (copiesDiag r) → ZMod p),
      ∀ f : ZMod p → ℂ, Bdd f → ∀ g : X p r → ℂ,
        ‖𝔼 h, avg f h * g h‖ ^ (2^r * copiesDiag r) ≤
          𝔼 ω, joint (fun _ : Fin r => commonSlope r) (base r f)
            (translates (line (a ω) g) (v ω)) := by
  obtain ⟨Ω,ii,nn,v,hv⟩ := common hr hp
  refine ⟨X p r × Ω,inferInstance,inferInstance,Prod.fst,fun z => v z.2,fun f hf g => ?_⟩
  let F := fun a : X p r => 𝔼 y, avg f (fun i => a i+y) * line a g y
  have h₁ : ‖𝔼 a, F a‖ ≤ 𝔼 a, ‖F a‖ := RCLike.norm_expect_le (K := ℂ)
  have hcnt : 0 < copiesDiag r := pow_pos (Nat.factorial_pos _) _
  rw [decompose]
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ _).trans ?_
  refine (expect_power (fun a => ‖F a‖) (fun _ => norm_nonneg _) (by positivity)).trans ?_
  conv_rhs => rw [← univ_product_univ,expect_product]
  refine expect_le_expect fun a _ => ?_
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (start hr hp hf g a) _).trans
    (hv _ (base_bound hf) (line a g))

#print axioms uniform
end Diag
end Cyclic.Orders.Flag
end
