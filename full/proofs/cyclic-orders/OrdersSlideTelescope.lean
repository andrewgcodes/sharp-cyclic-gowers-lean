import OrdersSlideApprox

/-! Consecutive approximants differ by genuine small
lifts after the correction. Sum the identities in the span. -/
noncomputable section
namespace Cyclic.Orders.Joint.Slide
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient residue_unique)
open Test (Sparse Tests horizon)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W] {m q J k n s : ℕ}
  {A : I → Z m} {z : W → I} {o : I} {F : I → ℝ}

omit [Fintype I] in
theorem telescope (hf : ∀ i, |F i| ≤ eps s)
    (h : ∀ n : ℕ, ∃ e, Correction A s (n • F) e) (n : ℕ) :
    ∃ e, Correction A s (n • F) e ∧ n • F - e ∈ space A s := by
  induction n with
  | zero =>
    rw [zero_smul]
    refine ⟨0,⟨fun i => by simpa using (eps_pos s).le,0,fun i => by simp⟩,?_⟩
    rw [sub_zero]
    exact (space A s).zero_mem
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv⟩ := h (n+1)
    refine ⟨v,hv,?_⟩
    have ht := (space A s).add_mem he (step hf hu hv)
    rwa [show (n+1) • F - v = (n • F - u) + (F + u - v) by
      rw [add_smul,one_smul];abel]

theorem small_mem (hf : ∀ i, |F i| ≤ eps s)
    (h : ∀ n : ℕ, ∃ e, Correction A s (n • F) e) : F ∈ space A s := by
  let V := space A s
  let _ : IsClosed (V : Set (I → ℝ)) := V.closed_of_finiteDimensional
  have hb (n : ℕ) : (n:ℝ) * ‖V.mkQ F‖ ≤ eps s := by
    obtain ⟨e,he,ht⟩ := telescope hf h n
    have he' : ‖e‖ ≤ eps s := (pi_norm_le_iff_of_nonneg (eps_pos s).le).mpr
      (fun i => by rw [Real.norm_eq_abs];exact he.1 i)
    have heq : V.mkQ (n • F) = V.mkQ e := (Submodule.Quotient.eq _).mpr ht
    rw [← Nat.cast_smul_eq_nsmul ℝ,map_smul] at heq
    have hn := congrArg norm heq
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)] at hn
    exact hn.le.trans ((Submodule.Quotient.norm_mk_le V e).trans he')
  apply (Submodule.Quotient.mk_eq_zero V).mp
  change V.mkQ F = 0
  by_contra hne
  obtain ⟨n,hn⟩ := exists_nat_gt (eps s / ‖V.mkQ F‖)
  exact (hb n).not_gt ((div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hn)

#print axioms telescope
#print axioms small_mem
end Cyclic.Orders.Joint.Slide
end
