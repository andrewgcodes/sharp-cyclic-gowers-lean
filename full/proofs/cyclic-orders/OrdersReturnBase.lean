import OrdersReturnRegular
import OrdersOrderedLift
import OrdersDropLinear

/-! The free input and the ordered suffix cost their product of ranks.
Neither factor needs any a priori dimension bound. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Module Ordered

def Ordinary (r K : ℕ) : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type} [AddCommGroup H] [Fintype H]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (F : Row r H V), A r n F →
    ∃ L : V →ₗ[ℚ] V, cost L ≤ K*n^r ∧ D r (K*n) (fun z => L (F z))

lemma ordinary_zero : Ordinary 0 1 := by
  intro n hn H V _ _ _ _ _ F _
  let W := Submodule.span ℚ ({F Fin.elim0} : Set V)
  obtain ⟨L,hl,hL⟩ := quotient W
  refine ⟨L,hl.le.trans ?_,D_zero.mpr (hL _ (Submodule.subset_span (Set.mem_singleton _)))⟩
  exact (finrank_span_le_card (R := ℚ) ({F Fin.elim0} : Set V)).trans (by simp)

lemma ordinary {K : ℕ} (h : Drop.Lower m 0 K) : Ordinary (m+1) K := by
  intro n hn H V _ _ _ _ _ F hF
  obtain ⟨L,hL,he⟩ := h hn (snocTable F) (snocTable_ok.mpr hF)
  exact ⟨L,hL,snocTable_err.mp he⟩

variable {U Z : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup Z] [Module ℚ Z]

omit [AddCommGroup H] in
lemma readout (F : H → Row r H V) :
    ∃ M : Row r H V →ₗ[ℚ] (H → V) →ₗ[ℚ] V,
      ∀ x z, M (F x) (fun t => F t z) = F x z := by
  let g := Fintype.linearCombination ℚ F
  obtain ⟨c,hc⟩ := Drop.innerInverse g
  let M : Row r H V →ₗ[ℚ] (H → V) →ₗ[ℚ] V :=
    ∑ i : H, ((LinearMap.proj i).comp c).smulRight (LinearMap.proj i)
  refine ⟨M,?_⟩
  intro x z
  have hg : g (Pi.single x 1) = F x := by
    simp [g,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  have he := hc (Pi.single x 1)
  rw [hg] at he
  simpa only [M,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,LinearMap.smul_apply,g,Fintype.linearCombination_apply,
    Finset.sum_apply,Pi.smul_apply] using congrFun he z

lemma tensor (M : U →ₗ[ℚ] Z →ₗ[ℚ] V) (W : Submodule ℚ U) (Y : Submodule ℚ Z)
    [Module.Finite ℚ W] [Module.Finite ℚ Y] :
    ∃ L : V →ₗ[ℚ] V, cost L ≤ finrank ℚ W * finrank ℚ Y ∧
      ∀ u ∈ W, ∀ v ∈ Y, L (M u v) = 0 := by
  let R := TensorProduct.lift (M.compl₁₂ W.subtype Y.subtype)
  obtain ⟨L,hl,hL⟩ := quotient R.range
  refine ⟨L,hl.le.trans (R.finrank_range_le.trans_eq finrank_tensorProduct),?_⟩
  intro u hu v hv
  apply hL
  exact ⟨TensorProduct.tmul ℚ (⟨u,hu⟩ : W) (⟨v,hv⟩ : Y), by simp [R]⟩

lemma bottom_estimate {K : ℕ} (h : Ordinary r K) (hn : 2 ≤ n)
    [FiniteDimensional ℚ U] [FiniteDimensional ℚ Z]
    {Y : H → U} {T : Row r H Z} (hY : Regular n Y) (hT : A r n T)
    (M : U →ₗ[ℚ] Z →ₗ[ℚ] V) :
    ∃ L : V →ₗ[ℚ] V, cost L ≤ 121*K*n^(r+1) ∧
      BottomErr r ((1210+K)*n) (fun x z => L (M (Y x) (T z))) := by
  obtain ⟨J,hJ,P,hP⟩ := regular_rank hn hY
  obtain ⟨B,hB,hb⟩ := h hn T hT
  obtain ⟨L,hL,he⟩ := tensor M (LinearMap.range (LinearMap.id-J))
    (LinearMap.range (LinearMap.id-B))
  have he' (x z) : L (M (Y x) (T z)) - L (M (J (Y x)) (T z)) =
      L (M (Y x-J (Y x)) (B (T z))) := by
    have hc := he (Y x-J (Y x)) ⟨Y x,rfl⟩ (T z-B (T z)) ⟨T z,rfl⟩
    rw [map_sub (M _),map_sub L,sub_eq_zero] at hc
    rw [← hc,map_sub M,LinearMap.sub_apply,map_sub]
  have hcost : cost L ≤ 121*K*n^(r+1) :=
    hL.trans ((Nat.mul_le_mul hJ hB).trans_eq (by ring))
  choose i hi using hP
  obtain ⟨u,hu⟩ := decode (X := Ordered.Idx (1210*n))
    (show Counting.size (Ordered.Idx (1210*n)) ≤ 2^((1210+K)*n) by
      rw [idx_size',add_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega))
  choose v hv using hu
  refine ⟨L,hcost,fun a z => L (M (P (u a)) (T z)),fun x => v (i x),?_⟩
  simp only [hv,← hi,he']
  let R : Z →ₗ[ℚ] (H → V) := LinearMap.pi fun x => L.comp (M (Y x-J (Y x)))
  exact (hb.map R).mono (by rw [add_mul]; omega)

theorem base {K : ℕ} (h : Ordinary r K) : Drop.Lower 0 r (121*K + (1210+K)) := by
  intro n hn H V _ _ _ _ _ F hF
  obtain ⟨M,hM⟩ := readout (F Fin.elim0)
  obtain ⟨L,hL,he⟩ := bottom_estimate h hn (B_zero.mp hF).1 (B_zero.mp hF).2 M
  rw [zero_add]
  refine ⟨L,hL.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),E_zero.mpr ?_⟩
  simp only [hM] at he
  exact he.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

#print axioms ordinary
#print axioms base
end Cyclic.Orders.Return
end
