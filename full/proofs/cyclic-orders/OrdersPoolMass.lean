import OrdersPoolOverlap

/-! Every approximate period with variation at most one third
is a difference of two atoms of mass at least exp(-4J). -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] [Fintype G]
open Real
variable {J : ℝ}

def atoms (Y : Law G) (J : ℝ) :=
  univ.filter (fun x => exp (-(4*J)) ≤ Y.mass x)

def light (Y : Law G) (J : ℝ) (x : G) :=
  if x ∈ atoms Y J then 0 else Y.mass x

omit [AddCommGroup G] in
lemma atoms_card (Y : Law G) (J : ℝ) : ((atoms Y J).card : ℝ) ≤ exp (4*J) := by
  have h : ∑ _x ∈ atoms Y J, exp (-(4*J)) ≤ ∑ x ∈ atoms Y J, Y.mass x :=
    sum_le_sum fun _ hx => (mem_filter.mp hx).2
  have h' := h.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun x _ _ => Y.nn x)).trans_eq Y.total)
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_one (by positivity)] at h'
  exact h'

omit [AddCommGroup G] in
lemma light_mass (Y : Law G) (hJ : 0 < J) (hy : Y.H ≤ J) :
    ∑ x, light Y J x ≤ 1/4 := by
  have h (x) : light Y J x * (4*J) ≤ Y.mass x * -log (Y.mass x) := by
    unfold light
    split
    · rw [zero_mul]
      exact mul_nonneg (Y.nn _) (neg_nonneg.mpr (log_nonpos (Y.nn _) (Y.le_one _)))
    rename_i hx
    rcases (Y.nn x).eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul]
    have hm := (not_le.mp (show ¬exp (-(4*J)) ≤ Y.mass x from fun e =>
      hx (mem_filter.mpr ⟨mem_univ _,e⟩))).le
    have ht := Real.log_le_log he hm
    rw [log_exp] at ht
    exact mul_le_mul_of_nonneg_left (by linarith) he.le
  have hh := sum_le_sum (s:=univ) (fun x _ => h x)
  rw [← sum_mul] at hh
  change _ ≤ Y.H at hh
  apply le_of_mul_le_mul_right _ (show 0 < 4*J by positivity)
  linarith only [hh,hy]

theorem captured {Y : Law G} (hJ : 0 < J) (hy : Y.H ≤ J) {v : G}
    (hv : variation Y v ≤ 1/3) : v ∈ atoms Y J - atoms Y J := by
  by_contra hh
  have h (x) : min (Y.mass x) (Y.mass (x+v)) ≤ light Y J x + light Y J (x+v) := by
    by_cases hx : x ∈ atoms Y J
    · have hz : x+v ∉ atoms Y J := fun e =>
        hh (mem_sub.mpr ⟨_,e,_,hx,add_sub_cancel_left _ _⟩)
      simpa only [light,if_pos hx,if_neg hz,zero_add] using min_le_right (Y.mass x) (Y.mass (x+v))
    have hn : 0 ≤ light Y J (x+v) := by unfold light;split;exact le_rfl;exact Y.nn _
    rw [show light Y J x = Y.mass x from if_neg hx]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hn)
  have h' := (overlap hv).trans (sum_le_sum fun x _ => h x)
  rw [sum_add_distrib,show (∑ x, light Y J (x+v)) = ∑ x, light Y J x from
    Equiv.sum_comp (Equiv.addRight v) (light Y J)] at h'
  linarith only [h',light_mass Y hJ hy]

#print axioms captured
end Cyclic.Orders.Joint.Pool
end
