import OrdersNetworkDropMax
import Mathlib.Analysis.SpecificLimits.Normed

/-! Scalar boxes for descent. For any finite collection of real
coefficients the rational spans of their bounded monomials grow at
most polynomially. Two consecutive spans therefore have dimensions
within a factor 3/2, with all required multiplications between them. -/

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module
open scoped Classical BigOperators
set_option autoImplicit false
variable {m d : ℕ} {ι : Type} [Fintype ι] {α : ℝ}
open Filter

lemma slow (f : ℕ → ℕ) (k : ℕ) (hf : 1 ≤ f 0) (hp : ∀ n, f n ≤ (n+1)^k) :
    ∃ n : ℕ, (f (n+1):ℝ) ≤ 3/2 * (f n:ℝ) := by
  by_contra! h
  have hlow (n : ℕ) : (3/2:ℝ)^n ≤ f n := by
    induction n with
    | zero => rw [pow_zero];exact_mod_cast hf
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (h n).le
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 3/2)
  obtain ⟨n,hn,h₁⟩ := ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2/3))).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change ((m+1:ℕ):ℝ)^k / (3/2:ℝ)^(m+1) < 2/3 at hn
  rw [div_lt_iff₀ (by positivity),pow_succ] at hn
  have hl : (f m:ℝ) ≤ ((m+1:ℕ):ℝ)^k := by exact_mod_cast hp m
  linarith only [hn,hl,hlow m]

def monomial (c : ι → ℝ) (n : ℕ) (u : ι → Fin (n+1)) := ∏ i, c i ^ (u i).val

def box (c : ι → ℝ) (n : ℕ) := Submodule.span ℚ (Set.range (monomial c n))

instance box_finite (c : ι → ℝ) (n : ℕ) : FiniteDimensional ℚ (box c n) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

lemma box_pos (c : ι → ℝ) (n : ℕ) : 1 ≤ finrank ℚ (box c n) := by
  have he : (1:ℝ) ∈ box c n :=
    Submodule.subset_span ⟨fun _ => 0,by simp [monomial]⟩
  apply Nat.pos_of_ne_zero
  intro h
  rw [Submodule.finrank_eq_zero.mp h,Submodule.mem_bot] at he
  exact one_ne_zero he

lemma box_bound (c : ι → ℝ) (n : ℕ) :
    finrank ℚ (box c n) ≤ (n+1)^Fintype.card ι :=
  (finrank_range_le_card (R := ℚ) (monomial c n)).trans_eq
    (by rw [Fintype.card_fun,Fintype.card_fin])

lemma enter (c : ι → ℝ) (n : ℕ) (j : ι) {z : ℝ} (hz : z ∈ box c n) :
    c j * z ∈ box c (n+1) := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨u,rfl⟩ := h
    let v : ι → Fin (n+1+1) := fun i => ⟨(u i).val + if i = j then 1 else 0,by
      have := (u i).isLt
      split <;> omega⟩
    refine Submodule.subset_span ⟨v,?_⟩
    simp only [monomial,v,pow_add,prod_mul_distrib]
    rw [mul_comm]
    congr 1
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add];exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm];exact Submodule.smul_mem _ _ hx

theorem scalars (c : ι → ℝ) :
    ∃ (A B : Submodule ℚ ℝ), FiniteDimensional ℚ A ∧ FiniteDimensional ℚ B ∧
      1 ≤ finrank ℚ A ∧ (finrank ℚ B:ℝ) ≤ 3/2 * finrank ℚ A ∧
        ∀ j, ∀ x ∈ A, c j * x ∈ B := by
  obtain ⟨n,hn⟩ := slow (fun n => finrank ℚ (box c n)) _ (box_pos c 0) (box_bound c)
  exact ⟨box c n,box c (n+1),inferInstance,inferInstance,box_pos c n,hn,fun j _ => enter c n j⟩

#print axioms scalars
end Cyclic.Orders.Drop
end
