import OrdersDropNearFourLattice
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Localization.Module

/-! The number of independent short lifts is bounded using only an
initial segment, without assuming a prior bound on the lattice rank. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Module Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Extract
open U3.Short (Inside box)

variable {ι : Type} [Fintype ι] {k n m : ℕ}

def rational (ι : Type) : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun z i := z i
  map_add' := by intro x y; ext; simp
  map_smul' := by intro a z; ext; simp

omit [Fintype ι] in
lemma rat_inj : Function.Injective (rational ι) := by
  intro x y h
  ext i
  exact Int.cast_injective (α:=ℚ) (congrFun h i)

omit [Fintype ι] in
lemma independent (S : Set (ι → ℤ)) (hS : S.Finite)
    (hk : k ≤ finrank ℤ (Submodule.span ℤ S)) :
    ∃ v : Fin k → ι → ℤ, (∀ i, v i ∈ S) ∧ LinearIndependent ℤ v := by
  let M := rational ι
  have : Module.Finite ℤ (Submodule.span ℤ (M '' S)) := Module.Finite.span_of_finite ℤ (hS.image M)
  have : Module.Finite ℚ (Submodule.span ℚ (M '' S)) := Module.Finite.span_of_finite ℚ (hS.image M)
  have he := (Submodule.equivMapOfInjective M rat_inj (Submodule.span ℤ S)).finrank_eq
  rw [Submodule.map_span,← Submodule.finrank_span_eq_finrank_span ℤ ℚ (M '' S)] at he
  obtain ⟨f,hf,_,hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (M '' S)
  let e := Fin.castLEEmb (hk.trans_eq he)
  choose v hv hh using fun i => hf (e i)
  refine ⟨v,hv,LinearIndependent.of_comp M ?_⟩
  rw [show M ∘ v = f ∘ e from funext hh]
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mpr (hl.comp e e.injective)

lemma count_independent {R R' : ℝ} {Λ : Submodule ℤ (ι → ℤ)} (v : Fin k → ι → ℤ)
    (hv : ∀ i, v i ∈ Λ) (hs : ∀ i, Inside R (v i)) (_hr : 0 ≤ R)
    (hi : LinearIndependent ℤ v) (h : k*(2:ℝ)^n*R ≤ R') :
    2^(n*k) ≤ (box Λ R').ncard := by
  let c := fun (z : Fin k → Fin (2^n)) i => ((z i).val : ℤ)
  let f := Fintype.linearCombination ℤ v
  have hf : Function.Injective (fun z => f (c z)) := by
    intro z w he
    have hc : c z = c w := hi.fintypeLinearCombination_injective he
    funext i
    exact Fin.ext (Int.ofNat_inj.mp (congrFun hc i))
  have hm (z) : f (c z) ∈ box Λ R' := by
    simp only [f,Fintype.linearCombination_apply]
    refine ⟨Submodule.sum_mem _ (fun i _ => Λ.smul_mem _ (hv i)),fun j => ?_⟩
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,c,Int.cast_natCast]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hc (i) : ((z i).val:ℝ) ≤ 2^n := by exact_mod_cast (z i).isLt.le
    calc
      _ ≤ ∑ _ : Fin k, (2:ℝ)^n * R := by
        apply sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul (hc i) (hs i j) (abs_nonneg _) (by positivity)
      _ ≤ R' := by simpa [mul_assoc] using h
  have hh := Fintype.card_le_of_injective
    (fun z => (⟨f (c z),(U3.Short.box_finite Λ R').mem_toFinset.mpr (hm z)⟩ : (U3.Short.box_finite Λ R').toFinset))
    (fun _ _ he => hf (congrArg Subtype.val he))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,Fintype.card_coe,
    ←Set.ncard_coe_finset,Set.Finite.coe_toFinset] at hh
  exact hh

lemma rank_bound {p : ℕ} (_hp : 0 < p) (Λ : Submodule ℤ (ι → ℤ))
    (hgen : Submodule.span ℤ (box Λ (p/(2:ℝ)^n)) = Λ)
    (hcard : (box Λ ((p:ℝ)/32)).ncard ≤ 2^m)
    (hsize : 32*k*2^(n/2) ≤ 2^n) (hbudget : m < n/2*k) :
    finrank ℤ Λ < k := by
  by_contra! h
  have hs := U3.Short.box_finite Λ ((p:ℝ)/2^n)
  obtain ⟨v,hv,hi⟩ := independent _ hs (h.trans_eq (congrArg (fun L : Submodule ℤ (ι → ℤ) =>
    finrank ℤ L) hgen.symm))
  have hh : (k:ℝ) * 2^(n/2) * (p/2^n) ≤ p/32 := by
    have ht : 32*(k:ℝ)*2^(n/2) ≤ 2^n := by exact_mod_cast hsize
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) p)]
  have hb := count_independent v (fun i => (hv i).1) (fun i => (hv i).2) (by positivity) hi hh
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hbudget)) (hb.trans hcard)

end Extract
end Cyclic.Orders.NearFour
end
