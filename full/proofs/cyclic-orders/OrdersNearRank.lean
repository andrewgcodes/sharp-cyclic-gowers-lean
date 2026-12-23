import OrdersNearSparse
import OrdersRank

/-! Near-endpoint growth with one common subset for every target
space, every labelling and every finite-dimensional error subspace. -/
noncomputable section
namespace Cyclic.Orders
open Sharp Module
open scoped Classical
set_option autoImplicit false

namespace Near
theorem simultaneous (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H : Type} [AddCommGroup H] [Fintype H]
      (A : H → Prop) (E : Params (k+1) H → Prop), (∀ x, E x → inside A x) →
      eps n ≤ Cube.pr E →
      ∃ S : H → Prop, (∀ x, S x → A x) ∧ eps (C*n) ≤ Cube.pr S ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (q : H → V)
          (D : Submodule ℚ V) [Module.Finite ℚ D],
          (∀ x, E x → alt (fun w => q (slot w x)) ∈ D) →
          ∃ R : ℕ, On q S (R + finrank ℚ D) ∧ (R:ℝ) ≤ (C:ℝ)*(n:ℝ)^((k:ℝ)+ε) := by
  obtain ⟨C,hc,h⟩ := near_sparse k he
  refine ⟨C,hc,?_⟩
  intro n hn H _ _ A E hi hd
  have he : eps n ≤ Cube.pr (exactCube (d:=k+1) A (universal E)) :=
    hd.trans (Cube.pr_mono fun x hx => ⟨hi x hx,universal_exact hx⟩)
  obtain ⟨S,hs,ht,R,hw,hr⟩ := h hn A (universal E) he
  refine ⟨S,hs,ht,?_⟩
  intro V _ _ q D _ hD
  obtain ⟨L,hL⟩ := universal_factor (E := E) (D.mkQ ∘ q) (by
    intro x hx
    simp only [Function.comp_apply,alt,← map_zsmul,← map_sum]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hD x hx))
  refine ⟨R,?_,hr⟩
  apply On.lift
  rw [← hL]
  exact hw.map L

#print axioms simultaneous

end Near

theorem near_rank (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H]
      (A : H → Prop) (E : Params k H → Prop) (K : ℝ), 2 ≤ K →
      (∀ x, E x → inside A x) → 1/K ≤ Cube.pr E →
      ∃ S : H → Prop, (∀ x, S x → A x) ∧ 1/K^C ≤ Cube.pr S ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (q : H → V)
          (D : Submodule ℚ V) [Module.Finite ℚ D],
          (∀ x, E x → alt (fun w => q (slot w x)) ∈ D) →
          ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧
            (finrank ℚ W:ℝ) ≤ C * Real.logb 2 (2*K)^((k:ℝ)-1+ε) + finrank ℚ D ∧
            ∀ x, S x → q x ∈ W := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨a,ha,h⟩ := Near.simultaneous m he
  let p := (m:ℝ)+ε
  let C := exponent a + ⌈(a:ℝ)*(12:ℝ)^p⌉₊
  have hx : exponent a ≤ C := Nat.le_add_right _ _
  have hC : (a:ℝ)*12^p ≤ C := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_add_left _ _))
  refine ⟨C,(show 1 ≤ exponent a by unfold exponent;omega).trans hx,?_⟩
  intro H _ _ A E K hK hi hd
  have hk : 0 < K := by linarith
  obtain ⟨ht,n,hn,hn',hs,hl⟩ := Control.Period.choose_scale
    (show 0 < 1/K by positivity) ((div_le_iff₀ hk).mpr (by linarith))
  rw [one_div, div_inv_eq_mul] at ht hn'
  obtain ⟨S,hS,hm,hh⟩ := h hn A E hi (hs.trans
    ((div_le_self (by positivity : 0 ≤ 1/K) (by norm_num)).trans hd))
  refine ⟨S,hS,(one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith : 1 ≤ K) hx)).trans ((scale_density hK hl a).trans hm),?_⟩
  intro V _ _ q D _ hr
  obtain ⟨R,⟨W,hW,hR,hq⟩,hbound⟩ := hh q D hr
  refine ⟨W,hW,(Nat.cast_le.mpr hR).trans ?_,hq⟩
  rw [Nat.cast_add,Nat.cast_succ,add_sub_cancel_right]
  refine add_le_add ?_ le_rfl
  have ht' : 0 ≤ Real.logb 2 (2*K) := zero_le_one.trans ht
  have hmul := Real.rpow_le_rpow (Nat.cast_nonneg n) hn' (show 0 ≤ p by unfold p; positivity)
  rw [mul_comm _ (12:ℝ),Real.mul_rpow (by norm_num) ht'] at hmul
  refine hbound.trans ((mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg a)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht' _)

#print axioms near_rank
end Cyclic.Orders
end
