import OrdersClockLinear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.ZMod

/-! For a linear dependence it suffices to test one extra
letter beyond a basis of the visible span. -/
noncomputable section
namespace Cyclic.Orders.Joint.Drift
open Finset
open NearFour (Vec)
open NearFour.Slope (Y read Gap Rep)
open NearFour.Metric (Close)
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {r n : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}
open Module
variable {K A X I : Type} [Field K] [AddCommGroup A] [Module K A] [Fintype I]

theorem frame (v : X → I → K) (P : X → A)
    (h : ∀ {J : Type} [Fintype J], Fintype.card J ≤ Fintype.card I + 1 →
      ∀ (f : J → X) (a : J → K), ∑ j, a j • v (f j) = 0 → ∑ j, a j • P (f j) = 0) :
    ∃ L : (I → K) →ₗ[K] A, ∀ x, L (v x) = P x := by
  obtain ⟨ι,b,_,he,hi⟩ := exists_linearIndependent' K v
  let _ := hi.finite
  let _ := Fintype.ofFinite ι
  have hc : Fintype.card ι ≤ Fintype.card I := by
    simpa using hi.fintype_card_le_finrank
  let T := Fintype.linearCombination K (v ∘ b)
  obtain ⟨g,hg⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)
  refine ⟨(Fintype.linearCombination K (P ∘ b)).comp g,fun x => ?_⟩
  have hm : v x ∈ LinearMap.range T := by
    rw [show LinearMap.range T = _ from Fintype.range_linearCombination K (v ∘ b),he]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨c,hc'⟩ := hm
  have hx : g (v x) = c := by
    rw [← hc']
    exact DFunLike.congr_fun hg c
  let f : Option ι → X := fun o => o.elim x b
  let a : Option ι → K := fun o => o.elim (-1) c
  have he' : ∑ j, a j • v (f j) = 0 := by
    rw [Fintype.sum_option]
    change (-1:K) • v x + (∑ i, c i • v (b i)) = 0
    rw [neg_one_smul,neg_add_eq_zero]
    exact hc'.symm.trans (Fintype.linearCombination_apply K (v ∘ b) c)
  have hh := h (J:=Option ι) (by rw [Fintype.card_option]; omega) f a he'
  rw [Fintype.sum_option] at hh
  change (-1:K) • P x + (∑ i, c i • P (b i)) = 0 at hh
  rw [neg_one_smul,neg_add_eq_zero] at hh
  rw [LinearMap.comp_apply,hx,Fintype.linearCombination_apply]
  exact hh.symm

#print axioms frame
end Cyclic.Orders.Joint.Drift
end
