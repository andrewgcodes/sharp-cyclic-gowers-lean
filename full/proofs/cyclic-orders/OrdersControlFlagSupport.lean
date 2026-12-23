import OrdersFlagDefs
import OrdersControlMultiForm
import OrdersNetworkQuantChange
import OrdersUnitsTransOrbit

/-! Every coefficient of degree at most r is supported on at most
r variables. Retain those variables, padding by zero when necessary. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Nil Nil.Bin
open Sharp (eps)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Mask
open Agreement.Multi (flat)
variable {m r d : ℕ}

abbrev Label (r m : ℕ) := Quant.Low (flat m r)
abbrev Pick (r m : ℕ) := Fin r → Option (Fin m)
def pull (σ : Pick r m) (x : Vec m) : Vec r := fun i => (σ i).elim 0 x

lemma pull_sub (σ : Pick r m) (x y : Vec m) :
    pull σ (x-y) = pull σ x - pull σ y := by
  funext i; simp only [pull,Pi.sub_apply];cases σ i <;> simp

lemma pull_neg (σ : Pick r m) (x : Vec m) : pull σ (-x) = -pull σ x := by
  funext i; simp only [pull,Pi.neg_apply];cases σ i <;> simp

lemma pull_norm (σ : Pick r m) (x : Vec m) : ‖pull σ x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  unfold pull
  cases σ i with
  | none => exact (norm_zero : ‖(0:ℝ)‖ = 0).le.trans (norm_nonneg x)
  | some j => exact norm_le_pi_norm _ j

lemma pull_int (σ : Pick r m) {x : Vec m} (hx : integral x) : integral (pull σ x) := by
  intro i
  unfold pull
  cases σ i with
  | none => exact ⟨0,by simp⟩
  | some j => exact hx j

lemma sum_le (a : Label r m) : ∑ i, a.val.val i ≤ r := by
  have h := a.property
  simpa [flat,grade,weight,Nat.lt_succ_iff] using h

theorem count (r m : ℕ) : Fintype.card (Label r m) ≤ (m+1)^r := by
  choose σ hσ using fun a : Label r m => Encoding.encode _ (sum_le a)
  have hi : Function.Injective σ := fun a b h => Subtype.ext (Subtype.ext
    ((hσ a).symm.trans ((congrArg Encoding.count h).trans (hσ b))))
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option] using
    Fintype.card_le_of_injective _ hi

lemma support (a : Label r m) :
    ∃ (σ : Pick r m) (q : Label r r),
      grade (flat r r) q.val = grade (flat m r) a.val ∧
      ∀ x, mon q.val.val (pull σ x) = mon a.val.val x := by
  let f := a.val.val
  let s := univ.filter fun i => f i ≠ 0
  have hzero (i) (hi : i ∉ s) : f i = 0 := by simpa [s] using hi
  have hs : ∑ i : s, f i.val = ∑ i, f i := by
    rw [Finset.sum_coe_sort]
    exact sum_subset (subset_univ _) fun i _ hi => hzero i hi
  have hc : Fintype.card s ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    have h := Finset.sum_le_sum (s:=univ) (f:=fun _ : s => 1) (g:=fun i => f i.val)
      (fun i _ => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp i.property).2)
    simpa using h.trans (hs.le.trans (sum_le a))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let g := Function.extend e (fun i : s => f i.val) (fun _ => 0)
  let σ := Function.extend e (fun i : s => some i.val) (fun _ => none)
  have hgs : ∑ j, g j = ∑ i, f i := by
    refine Eq.trans ?_ hs
    exact (Fintype.sum_of_injective e e.injective _ g
      (fun i hi => Function.extend_apply' _ _ _ hi)
      (fun i => (e.injective.extend_apply _ _ i).symm)).symm
  have hw : weight (flat r r).w g ≤ r := by
    simpa only [flat,weight,one_mul,hgs] using! (show ∑ i, f i ≤ r from sum_le a)
  let Q : Index (flat r r) := ⟨g,hw.trans (Nat.le_succ _)⟩
  refine ⟨σ,⟨Q,Nat.lt_succ_of_le hw⟩,?_,fun x => ?_⟩
  · simpa only [grade,weight,flat,one_mul] using! hgs
  change (∏ j, Period.bin (g j) (pull σ x j)) = ∏ i, Period.bin (f i) (x i)
  have ht : ∏ i : s, Period.bin (f i.val) (x i.val) = ∏ i, Period.bin (f i) (x i) := by
    rw [Finset.prod_coe_sort s (fun i => Period.bin (f i) (x i))]
    apply prod_subset (subset_univ _)
    intro i _ hi; rw [hzero i hi,Period.bin_zero]
  refine Eq.trans ?_ ht
  symm
  apply Fintype.prod_of_injective e e.injective
  · intro i hi
    rw [show g i = 0 from Function.extend_apply' _ _ _ hi,Period.bin_zero]
  intro i
  simp only [g,pull,σ,e.injective.extend_apply,Option.elim_some]

#print axioms count
#print axioms support
end Mask
end Cyclic.Orders.Flag
end
