import OrdersLayersFlagDefs

/-! Charging the marked element of a nonempty subset gives its
cardinality exactly. This cancels the nonconstant powers in the
derivative in the head slot. -/
noncomputable section
namespace Cyclic.Orders.Flag.Primitive
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {r : ℕ}

lemma insert_sum (i : Fin r) (g : Word r → ℝ) :
    (∑ I ∈ (univ.erase i).powerset, g (insert i I)) =
      ∑ I : Word r, if i ∈ I then g I else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun I _ => insert i I) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun I _ => mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩
  · intro I hI J hJ he
    have hi := notMem_of_mem_powerset_of_notMem hI (notMem_erase i univ)
    have hj := notMem_of_mem_powerset_of_notMem hJ (notMem_erase i univ)
    simpa only [erase_insert hi,erase_insert hj] using congrArg (fun w => erase w i) he
  intro I hI
  exact ⟨I.erase i,mem_powerset.mpr (erase_subset_erase i (subset_univ I)),
    insert_erase (mem_filter.mp hI).2⟩

lemma pointed (g : Word r → ℝ) :
    (∑ i : Fin r, ∑ I ∈ (univ.erase i).powerset, g (insert i I)) =
      ∑ I : Word r, (I.card:ℝ) * g I := by
  simp_rw [insert_sum]
  rw [sum_comm]
  exact sum_congr rfl fun I _ => by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]

theorem head_cancel (g : Word r → ℝ) :
    (∑ I : Word r, coef I.card * g I) +
      (∑ i : Fin r, ∑ I ∈ (univ.erase i).powerset, coeff I.card * g (insert i I)) = g ∅ := by
  let f := fun I : Word r => coeff (I.card-1) * g I
  have he (i : Fin r) : (∑ I ∈ (univ.erase i).powerset, coeff I.card * g (insert i I)) =
      ∑ I ∈ (univ.erase i).powerset, f (insert i I) := by
    apply sum_congr rfl
    intro I hI
    have hi := notMem_of_mem_powerset_of_notMem hI (notMem_erase i univ)
    dsimp only [f]
    rw [card_insert_of_notMem hi,Nat.add_sub_cancel]
  simp_rw [he]
  rw [pointed,← sum_add_distrib,sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp [coef]
  intro I _ hI
  have hc := card_pos.mpr (nonempty_iff_ne_empty.mpr hI)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
  dsimp only [f]
  rw [hj,Nat.succ_sub_one,Nat.cast_succ,← mul_assoc,← add_mul,coef_step,zero_mul]

#print axioms head_cancel
end Cyclic.Orders.Flag.Primitive
end
