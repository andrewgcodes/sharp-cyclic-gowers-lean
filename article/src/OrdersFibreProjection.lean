import OrdersFibreCoarseDefs
import OrdersNetworkUses
import NetworkDilationGrowth
import OrdersCoefficientsBoxes

/-! A scaled pivot for metric changes of coordinates. Each witness
clears its own denominator before the minor is chosen. Only the
selected rows of the resulting system contribute to the error. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Coarse
open Network Network.Dilation
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {B : Balls V} {D : Finset V} {k d n m t p e b j : ℕ}

open Matrix

lemma stable_nat (hB : Short.Lift.Stable B) {x : V} (a : ℕ) (hx : B.near t x) :
    B.near t (a • x) := by simpa only [Nat.cast_smul_eq_nsmul] using hB (a:ℚ) hx

lemma metric_transfer {ι : Type} {w : ι → Vec d} (piv : Short.Pivot w n)
    (v : ι → Vec k) (hB : Short.Lift.Stable B) (A : Read d V) (P : Read k V)
    (h : ∀ i, B.near t (A (rat (w i)) - P (rat (v i)))) (z : Q d) :
    B.near (d*t) (piv.D • A z -
      (A (mapQ piv.proj z) + P (mapQ (transferMatrix piv v) z))) := by
  rw [transfer_apply,mapQ,mulVecLin_apply,piv.proj_rat,map_sub,map_smul,Nat.cast_smul_eq_nsmul]
  have he (u : Fin piv.k → ℚ) :
      B.near (d*t) (A (u ᵥ* piv.R.map (fun a => (a:ℚ))) -
        P (u ᵥ* (Matrix.of (fun i => rat (v (piv.row i)))))) := by
    rw [vecMul_eq_sum,vecMul_eq_sum,map_sum,map_sum,← sum_sub_distrib]
    have hx (i : Fin piv.k) :
        B.near t (A (u i • rat (w (piv.row i))) - P (u i • rat (v (piv.row i)))) := by
      rw [map_smul,map_smul,← smul_sub]
      exact hB _ (h _)
    exact B.mono (Nat.mul_le_mul_right _ (by rw [card_univ,Fintype.card_fin]; exact piv.le))
      (Short.Lift.sum_near B _ hx univ)
  rw [sub_add_eq_sub_sub,sub_sub_cancel]
  exact he _

lemma eval_int (P : Fin k → V) (v : Vec k) :
    Fintype.linearCombination ℚ P (rat v) = Denom.Exact.ev P v :=
  Short.Individual.evaluate_int P v

lemma metric_split {ι : Type} {w : ι → Vec d} (hB : Short.Lift.Stable B)
    (A : Read d V) (P : Fin k → V) (hw : ∀ i, Small n (w i))
    (hv : ∀ i, Thick B t (RBox b P) (A (rat (w i)))) :
    ∃ (N : ℕ) (R : IMat d d) (M : IMat k d), 0 < N ∧ N ≤ Short.height d (2^b*n) ∧
      (∀ i j, (R i j).natAbs ≤ Short.bound d (2^b*n)) ∧
      (∀ i j, (M i j).natAbs ≤ d * (Short.height d (2^b*n) * 2^b)) ∧
      (∀ i, mapQ R (rat (w i)) = 0) ∧
      ∀ z, B.near (d*t) (N • A z -
        (A (mapQ R z) + Fintype.linearCombination ℚ P (mapQ M z))) := by
  choose y hy he using hv
  unfold RBox at hy
  choose q v hq hq' hv' hval using hy
  let u := fun i j => (q i : ℤ) * w i j
  have hu (i) : Small (2^b*n) (u i) := by
    intro j
    rw [show u i j = _ from rfl,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (hq' i) (hw i j)
  have hur (i) : rat (u i) = q i • rat (w i) := by
    ext j
    simp [rat,u,nsmul_eq_mul]
  obtain ⟨piv⟩ := Short.exists_pivot u hu
  refine ⟨piv.D,piv.proj,transferMatrix piv v,piv.D_pos,piv.D_le,piv.proj_le,
    transfer_bound piv v hv',?_,metric_transfer piv v hB A _ ?_⟩
  · intro i
    have h : mapQ piv.proj (rat (u i)) = 0 :=
      (piv.proj_zero_iff _).mpr (Submodule.subset_span (Set.mem_range_self i))
    rw [hur,map_nsmul,← Nat.cast_smul_eq_nsmul ℚ] at h
    exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (hq i).ne')
  · intro i
    rw [hur,map_nsmul,eval_int,← hval,← smul_sub]
    exact stable_nat hB _ (he i)

#print axioms metric_split
end Coarse
end Cyclic.Orders.Agreement
end
