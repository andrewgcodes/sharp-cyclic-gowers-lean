import OrdersUniversal
import ControlPeriodTransfer

/-!
# Sparse rational rank for every order

The subset is chosen once, before the target vector space, the labels
and the finite-dimensional error space. The power and constants are
independent of the domain group and all alphabets.
-/
noncomputable section
namespace Cyclic.Orders
open Sharp Module
open scoped Classical
set_option autoImplicit false

def exponent (C : ℕ) := C * 12^C + 24*C

lemma scale_dim {t : ℝ} {n : ℕ} (ht : 1 ≤ t) (h : (n:ℝ) ≤ t*12) (C : ℕ) :
    ((C*n^C:ℕ):ℝ) ≤ exponent C * t ^ exponent C := by
  have hc : C ≤ exponent C := (Nat.le_mul_of_pos_right C
    (show 0 < 12^C by positivity)).trans (Nat.le_add_right _ _)
  have hs : (C:ℝ)*12^C ≤ (exponent C:ℝ) := by
    exact_mod_cast (show C*12^C ≤ exponent C from Nat.le_add_right _ _)
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h C)
    (Nat.cast_nonneg C))
  rw [mul_comm t,mul_pow,← mul_assoc]
  exact mul_le_mul hs (pow_le_pow_right₀ ht hc) (pow_nonneg (zero_le_one.trans ht) _)
    (Nat.cast_nonneg _)

lemma scale_density {K : ℝ} (hK : 2 ≤ K) {n : ℕ} (hn : (1/K/2)^12 ≤ eps n) (C : ℕ) :
    1/K^exponent C ≤ eps (C*n) := by
  have h : 0 < K := by linarith
  have hl : 1/K^2 ≤ 1/K/2 := by
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hw := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/K^2 by positivity) hl 12
  have hu := pow_le_pow_left₀ (show (0:ℝ) ≤ (1/K^2)^12 by positivity) (hw.trans hn) C
  rw [div_pow,one_pow,← pow_mul,div_pow,one_pow,← pow_mul,← eps_pow,Nat.mul_comm n] at hu
  exact le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith : 1 ≤ K)
      (show 2*12*C ≤ exponent C from Nat.le_add_left _ _))) hu

theorem sparse_rank (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H]
      (A : H → Prop) (E : Params k H → Prop) (K : ℝ), 2 ≤ K →
      (∀ x, E x → inside A x) → 1/K ≤ Cube.pr E →
      ∃ S : H → Prop, (∀ x, S x → A x) ∧ 1/K^C ≤ Cube.pr S ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℚ V] (q : H → V)
          (D : Submodule ℚ V) [Module.Finite ℚ D],
          (∀ x, E x → alt (fun w => q (slot w x)) ∈ D) →
          ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧
            (finrank ℚ W:ℝ) ≤ C * Real.logb 2 (2*K)^C + finrank ℚ D ∧
            ∀ x, S x → q x ∈ W := by
  obtain ⟨C,hc,h⟩ := simultaneous k
  refine ⟨exponent C,by unfold exponent;omega,?_⟩
  intro H _ _ A E K hK hi hd
  have hk : 0 < K := by linarith
  obtain ⟨ht,n,hn,hn',hs,hl⟩ := Control.Period.choose_scale
    (show 0 < 1/K by positivity) ((div_le_iff₀ hk).mpr (by linarith))
  rw [one_div, div_inv_eq_mul] at ht hn'
  obtain ⟨S,hS,hm,hh⟩ := h hn A E hi (hs.trans
    ((div_le_self (by positivity : 0 ≤ 1/K) (by norm_num)).trans hd))
  refine ⟨S,hS,(scale_density hK hl C).trans hm,?_⟩
  intro V _ _ q D _ he
  obtain ⟨W,hf,hr,hw⟩ := hh q D he
  refine ⟨W,hf,(Nat.cast_le.mpr hr).trans ?_,hw⟩
  rw [Nat.cast_add]
  exact add_le_add (scale_dim ht hn' C) le_rfl

#print axioms sparse_rank
end Cyclic.Orders
end
