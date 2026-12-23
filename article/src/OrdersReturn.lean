import OrdersReturnChain
import OrdersRank

/-! Sharp rational sparse rank at every order. The good set is chosen
before the target space, the labels and the finite-dimensional error space.
At order k the exponent is k−1, including for even-order groups. -/

noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Module

theorem table_rank (s : ℕ) : Rank s := by
  apply ranks _ (fun m => chain m 0)
  intro r
  refine ⟨Ordered.extendCost,?_⟩
  intro l hl H V _ _ _ _ S F hF h
  exact Ordered.A.extend hl S F hF h

theorem freiman_rank (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type} [AddCommGroup H]
      [Fintype H] [AddCommGroup V] [Module ℚ V] (P : Steps s H → Prop)
      (F : Steps s H → V), eps n ≤ pr P → Separate P F →
      ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧ finrank ℚ W ≤ C*n^s ∧
        eps (C*n) ≤ pr (fun x => P x ∧ F x ∈ W) :=
  separate_rank (table_rank s)

theorem exact_sparse (k : ℕ) : Goal.ExactSparse k := exact_of_rank table_rank k

theorem simultaneous (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H : Type} [AddCommGroup H] [Fintype H]
      (A : H → Prop) (E : Params k H → Prop), (∀ x, E x → inside A x) →
      eps n ≤ Cube.pr E →
      ∃ S : H → Prop, (∀ x, S x → A x) ∧ eps (C*n) ≤ Cube.pr S ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (q : H → V)
          (D : Submodule ℚ V) [Module.Finite ℚ D],
          (∀ x, E x → alt (fun w => q (slot w x)) ∈ D) →
          On q S (C*n^(k-1) + finrank ℚ D) := by
  obtain ⟨C,hc,h⟩ := exact_sparse k
  refine ⟨C,hc,?_⟩
  intro n hn H _ _ A E hi hd
  have he : eps n ≤ Cube.pr (exactCube (d:=k) A (universal E)) :=
    hd.trans (Cube.pr_mono fun x hx => ⟨hi x hx,universal_exact hx⟩)
  obtain ⟨S,hs,ht,hw⟩ := h hn A (universal E) he
  refine ⟨S,hs,ht,?_⟩
  intro V _ _ q D _ hD
  obtain ⟨L,hL⟩ := universal_factor (E := E) (D.mkQ ∘ q) (by
    intro x hx
    simp only [Function.comp_apply,alt,← map_zsmul,← map_sum]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hD x hx))
  apply On.lift
  rw [← hL]
  exact hw.map L

theorem sparse_rank (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H]
      (A : H → Prop) (E : Params k H → Prop) (K : ℝ), 2 ≤ K →
      (∀ x, E x → inside A x) → 1/K ≤ Cube.pr E →
      ∃ S : H → Prop, (∀ x, S x → A x) ∧ 1/K^C ≤ Cube.pr S ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (q : H → V)
          (D : Submodule ℚ V) [Module.Finite ℚ D],
          (∀ x, E x → alt (fun w => q (slot w x)) ∈ D) →
          ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧
            (finrank ℚ W:ℝ) ≤ C * Real.logb 2 (2*K)^(k-1) + finrank ℚ D ∧
            ∀ x, S x → q x ∈ W := by
  obtain ⟨a,ha,h⟩ := simultaneous k
  let C := exponent a + a * 12^(k-1)
  have hx : exponent a ≤ C := Nat.le_add_right _ _
  refine ⟨C,(show 1 ≤ exponent a by unfold exponent; omega).trans hx,?_⟩
  intro H _ _ A E K hK hi hd
  have hk : 0 < K := by linarith
  obtain ⟨ht,n,hn,hn',hs,hl⟩ := Control.Period.choose_scale
    (show 0 < 1/K by positivity) ((div_le_iff₀ hk).mpr (by linarith))
  rw [one_div, div_inv_eq_mul] at ht hn'
  obtain ⟨S,hS,hm,hh⟩ := h hn A E hi (hs.trans
    ((div_le_self (by positivity : 0 ≤ 1/K) (by norm_num)).trans hd))
  refine ⟨S,hS,(one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith : 1 ≤ K) hx)).trans ((scale_density hK hl a).trans hm),?_⟩
  intro V _ _ q D _ he
  obtain ⟨W,hf,hr,hw⟩ := hh q D he
  refine ⟨W,hf,(Nat.cast_le.mpr hr).trans ?_,hw⟩
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  refine add_le_add ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg n) hn' (k-1)) (Nat.cast_nonneg a)).trans ?_) le_rfl
  rw [mul_comm _ (12:ℝ),mul_pow,← mul_assoc]
  have hcoef : (a:ℝ)*12^(k-1) ≤ C := by
    exact_mod_cast (show a*12^(k-1) ≤ C from Nat.le_add_left _ _)
  exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg (zero_le_one.trans ht) _)

#print axioms table_rank
#print axioms freiman_rank
#print axioms exact_sparse
#print axioms simultaneous
#print axioms sparse_rank
end Cyclic.Orders.Return
end
