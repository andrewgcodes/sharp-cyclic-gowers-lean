import OrdersGowersFlagMean
import OrdersGowersFlagJensen
import OrdersReturnFlagProper
import OrdersBracketFlagDefs

/-! Remove proper terms and symmetrize the phase with all three
auxiliary parameters still averaged. Only the common translation
parameters in the phase functions are chosen. -/
noncomputable section
namespace Cyclic.Orders.Flag.Freeze
open Finset Gowers
open NearFour (Vec)
open NearFour.Exact (edge)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r p m : ℕ}

def input (T : Tensor r m) (Z : ZMod p → Vec m)
    (b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ) (h : X p r) :=
  T (Z ∘ h) + ∑ i, b i h

def shifted (T : Tensor r m) (Z : ZMod p → Vec m) (s h : X p r) :=
  T (fun i => edge Z (s i) (h i))

variable {w : ZMod p → ℝ} {f : ZMod p → ℂ}

theorem proper [NeZero p] (hr : 1 ≤ r) (γ : Fin m → ZMod p)
    (hw : ∀ t, 0 < w t) (hm : (𝔼 t, w t) = 1)
    (hf : Bdd f) (T : Tensor r m) (Z : ZMod p → Vec m)
    (b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ) (hb : Proper b) :
    ∃ s, |testMean γ w f (input T Z b)|^(2^r) ≤ testMean γ w f (shifted T Z s) := by
  unfold testMean
  refine common w _ _ (fun t => (hw t).le) hm (by positivity) ?_
  intro t x y
  refine remove_proper hr (fourthFn f x y t) (fourthFn_bdd hf _ _ _) (input T Z b)
    (centered γ t) T (fun _ => Z) (fun i h => b i h (centered γ t)) ?_ ?_
  · intro h
    rw [input,LinearMap.add_apply,LinearMap.sum_apply]
    rfl
  intro i h a
  rw [hb]

theorem diagonal [Fact (Nat.Prime p)] (hJ : PhaseJensen p r m) (γ : Fin m → ZMod p)
    (hw : ∀ t, 0 < w t) (hm : (𝔼 t, w t) = 1)
    (hf : Bdd f) (V : X p r → Vec m →ₗ[ℝ] ℝ) :
    ∃ (a : X p r) (b : Fin (copiesDiag r) → ZMod p),
      |testMean γ w f V|^(2^r * copiesDiag r) ≤
        testMean γ w f (phase V a b (commonSlope r)) := by
  obtain ⟨Ω,_,_,a,b,H⟩ := hJ
  let L (V : X p r → Vec m →ₗ[ℝ] ℝ) (t x y : ZMod p) :=
    (𝔼 h, avg (fourthFn f x y t) h * e (- V h (centered γ t))).re
  have hp : 0 < 2^r * copiesDiag r := Nat.mul_pos (by positivity) (pow_pos (Nat.factorial_pos _) _)
  obtain ⟨i,hi⟩ := common w (L V) (fun i => L (phase V (a i) (b i) (commonSlope r)))
    (fun t => (hw t).le) hm hp (fun t x y =>
      (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _).trans
        (H (fourthFn f x y t) (fourthFn_bdd hf _ _ _) V (centered γ t)))
  exact ⟨a i,b i,hi⟩

#print axioms proper
#print axioms diagonal
end Cyclic.Orders.Flag.Freeze
end
