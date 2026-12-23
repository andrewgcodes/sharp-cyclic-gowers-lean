import OrdersCoordFlagDefs
import OrdersCoordExactFourRate
import OrdersShortFlag

/-! Reuse the normed quotient and rounding bounds with two independent
logarithmic scales. Only the rank bound for the reduction depends on
the fixed order. -/
noncomputable section
namespace Cyclic.Orders.Flag.Project
open Module NearFour NearFour.Exact.Grid
open scoped Classical
set_option autoImplicit false

theorem frames (k A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (Λ : Submodule ℤ E), (∀ R : ℝ, {x : E | x ∈ Λ ∧ ‖x‖ ≤ R}.Finite) →
        ∀ {d : ℕ}, finrank ℝ (Submodule.span ℝ (Λ : Set E)) ≤ d → d ≤ A*t^k →
        ∃ h ≤ d, Nonempty (System Λ h ((2:ℝ)^(C*t^2))) := by
  obtain ⟨C,hC,hf⟩ := seysen k A hA
  refine ⟨C,hC,?_⟩
  intro t ht E inst inst' fin Γ hΓ d hd hdim
  obtain ⟨b,u,hb,hu,he,hp,hk,hδ⟩ := hf t ht (hd.trans hdim) Γ hΓ rfl
  exact ⟨_,hd,⟨b,u,hb,hu,fun x hx => he x (Submodule.subset_span hx),hp,hk,hδ⟩⟩

variable {p m d h u q J n N : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {D D' T W : ℝ}

theorem finish (F : System (lattice γ χ) h D) (C : Cut m d h u T)
    (hY : C.Y = F.omitLong W) (G : System (C.projected γ χ) q D')
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hW : 0 < W) (hhalf : W < 1/2)
    (hi : ∀ v, Coord.integral v → Coord.integral (C.b v))
    (hb : ∀ v, ‖C.b v‖ ≤ (2:ℝ)^(J*n)*‖v‖)
    (h4 : 4 ≤ (2:ℝ)^(J*n)) (hn : n ≤ N)
    (h₀ : D ≤ (2:ℝ)^(J*n)) (h₁ : D' ≤ (2:ℝ)^(J*n))
    (h₂ : (q:ℝ) ≤ 2^(J*n)) (h₃ : 1 ≤ (2:ℝ)^(J*n)*W)
    (h₄ : T ≤ (2:ℝ)^(J*N)) (h₅ : h ≤ 2^(J*N)) :
    Nonempty (Exact.Projection γ χ u q ((2:ℝ)^(10*J*n)) W (2^(10*J*N))) := by
  let K := (2:ℝ)^(J*n)
  let U := (2:ℝ)^(J*N)
  have hKU : K ≤ U := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left J hn)
  have hu : 4 ≤ U := h4.trans hKU
  have hle : K ≤ K^10 := le_self_pow₀ (by change 4 ≤ K at h4; linarith) (by decide)
  have hwide : 1 ≤ U*W := h₃.trans (mul_le_mul_of_nonneg_right hKU hW.le)
  have hm : h * 2^(9*J*N) ≤ 2^(10*J*N) := by
    refine (Nat.mul_le_mul_right _ h₅).trans_eq ?_
    rw [← pow_add]; congr 1; ring
  have hcost := block_budget hu hD hD' (h₀.trans hKU) (h₁.trans hKU) (h₂.trans hKU) h₄ hwide
  rw [← scales]
  refine assemble F C hY G hD hD' (by positivity) hW hhalf hi
    (fun v => (hb v).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg v)))
    (shift_budget h4 hD h₀ h₃ hW) (h₁.trans hle) (h₂.trans hle) (by positivity) hm ?_
  push_cast
  simpa only [U,scales] using hcost

#print axioms frames
#print axioms finish
end Cyclic.Orders.Flag.Project
