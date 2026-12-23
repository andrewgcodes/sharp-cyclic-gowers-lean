import OrdersCoord

/-! Exact first tensorization constant in the manuscript. At a fixed
centre choose all plus lines or all minus lines, with one extra spoke
of the opposite sign. Average over the extra spoke and the centre. -/
noncomputable section
namespace Cyclic.Orders.Root
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} {H : Type} [AddCommGroup H]

lemma spoke_span (a b : Index d) (hb : b ≠ a) (s : Bool) :
    (⊤ : AddSubgroup (Params d H)) ≤
      line a b (!s) ⊔ (univ.erase a).sup (fun i => line a i s) := by
  let K : AddSubgroup (Params d H) :=
    line a b (!s) ⊔ (univ.erase a).sup (fun i => line a i s)
  have h (i : Index d) (hi : i ≠ a) : line a i s ≤ K :=
    (Finset.le_sup (s := univ.erase a) (f := fun i => line (H := H) a i s)
      (mem_erase.mpr ⟨hi,mem_univ _⟩)).trans le_sup_right
  have h' : line a b (!s) ≤ K := le_sup_left
  have hd (t : H) : double a t ∈ K := by
    have h1 := h b hb
    cases s
    · exact double_mem h' h1 t
    · exact double_mem h1 h' t
  intro x _
  refine decomp_mem (K := K) a x hd (fun j _ t => ?_)
  by_cases hj : j = a
  · simp [hj]
  have hv := h j hj
  cases s
  · exact diff_mem hv t
  have he := K.sub_mem (dir_mem hv t) (hd t)
  convert he using 1
  simp only [dir,double,if_true]
  abel

variable [Fintype H] (ν : Law (Params d H))

lemma spoke_bound (a b : Index d) (hb : b ≠ a) (s : Bool) :
    ν.KL (Law.unif _) ≤ e ν a b (!s) + ∑ j ∈ univ.erase a, e ν a j s := by
  rw [← loss_top]
  apply (loss_mono ν (spoke_span a b hb s)).trans
  exact (loss_sup ν _ _).trans
    (add_le_add le_rfl (loss_sup_finset ν (univ.erase a) (fun i => line a i s)))

lemma centre_bound (a : Index d) :
    (2:ℝ) * d * ν.KL (Law.unif _) ≤
      ((d:ℝ)+1) * ∑ j ∈ univ.erase a, ∑ s : Bool, e ν a j s := by
  have h (s : Bool) :
      (d:ℝ) * ν.KL (Law.unif _) ≤
        (∑ j ∈ univ.erase a, e ν a j (!s)) + (d:ℝ) * ∑ j ∈ univ.erase a, e ν a j s := by
    have he := sum_le_sum (s := univ.erase a)
      (fun b hb => spoke_bound ν a b (mem_erase.mp hb).1 s)
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ a),
      card_univ,Fintype.card_fin,Nat.add_sub_cancel] using he
  have ht := h true
  have hf := h false
  simp only [Bool.not_true,Bool.not_false,Fintype.sum_bool,sum_add_distrib] at ht hf ⊢
  linarith only [ht,hf]

/-- Each unordered line is counted twice here, giving the coefficient
2d in the ordered sum, with n=d+1. -/
theorem global_sharp :
    (2:ℝ) * d * ν.KL (Law.unif _) ≤
      ∑ a : Index d, ∑ b ∈ univ.erase a, ∑ s : Bool, e ν a b s := by
  have h := sum_le_sum (s := univ) (fun a _ => centre_bound ν a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_sum] at h
  exact le_of_mul_le_mul_left h (by positivity)

#print axioms spoke_span
#print axioms global_sharp
end Cyclic.Orders.Root
