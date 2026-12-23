import OrdersDenomExactFourFrame
import OrdersApexExactFourFinish
import OrdersDropNearFourDigits

/-! Exceptional axes retain one fractional part each. Their integer
contributions use a single list of bounded digits, using the product of
the widths rather than a uniform bound on the largest one. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Periods
open Finset Module Anchor
open scoped Classical
set_option autoImplicit false

variable {d l r s t n B : ℕ} {U : Vec d}

def idx (s : Finset (Fin l)) (i : Fin s.card) := (s.equivFin.symm i).val

lemma idx_mem (s : Finset (Fin l)) (i : Fin s.card) : idx s i ∈ s :=
  (s.equivFin.symm i).property

lemma sum_idx (S : Finset (Fin l)) (f : Fin l → ℝ) :
    ∑ j, f (idx S j) = ∑ i ∈ S, f i := by
  have h : ∑ j, f (idx S j) = ∑ i : ↥S, f i.val :=
    S.equivFin.symm.sum_comp (fun i : ↥S => f i.val)
  rw [h,univ_eq_attach,sum_attach S f]

def subsetVec (s : Finset (Fin l)) (x : Vec l) : Vec s.card := fun i => x (idx s i)

lemma partition (S : Finset (Fin l)) (v x : Vec l) :
    dot v x = dot (subsetVec Sᶜ v) (subsetVec Sᶜ x) + dot (subsetVec S v) (subsetVec S x) := by
  simp only [dot_apply,subsetVec]
  rw [sum_idx _ (fun i => v i*x i),sum_idx _ (fun i => v i*x i),add_comm,sum_add_sum_compl]

def exceptional (t : ℕ) (F : Frame n B U l) := univ.filter (fun i => 2^(t^9) ≤ F.width i)

lemma exceptions (ht : 2 ≤ t) (F : Frame n (B*t^17) U l) :
    (exceptional t F).card ≤ B*t^8 := by
  let S := exceptional t F
  have hp : (2^(t^9))^S.card ≤ 2^(B*t^17) := by
    rw [← prod_const]
    refine (prod_le_prod' (fun i hi => ((mem_filter.mp hi).2).trans
      (Nat.le_add_left (F.width i) 2))).trans ?_
    refine le_trans ?_ F.product
    exact prod_le_prod_of_subset_of_one_le (subset_univ _) (fun _ _ => Nat.zero_le _)
      (fun _ _ _ => by omega)
  rw [← pow_mul] at hp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^9 by positivity)
  exact ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hp).trans_eq (by ring)

def mask (S : Finset (Fin l)) (x : Vec l) (i : Fin l) : ℤ :=
  if i ∈ S then ⌊x i⌋ else 0

lemma mask_bound (S : Finset (Fin l)) {x : Vec l} {W : Fin l → ℕ}
    (h : ∀ i, |x i| ≤ W i) (i : Fin l) : (mask S x i).natAbs ≤ W i + 1 := by
  unfold mask
  split
  · have he := abs_le.mp (h i)
    have hw : |(⌊x i⌋:ℝ)| ≤ (W i:ℝ)+1 :=
      abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x i)],by linarith [Int.floor_le (x i)]⟩
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hw
    exact_mod_cast hw
  simp

lemma restricted_sum (S : Finset (Fin l)) (v x : Vec l) :
    dot (subsetVec S v) (subsetVec S x) =
      dot (subsetVec S v) (fun i => Int.fract (x (idx S i))) + Denom.Exact.ev v (mask S x) := by
  have hm : Denom.Exact.ev v (mask S x) = ∑ i ∈ S, v i*(⌊x i⌋:ℝ) := by
    rw [Denom.Exact.ev,← sum_filter_of_ne (s := univ) (p := fun i => i ∈ S)
      (fun i _ hi => by by_contra hn; exact hi (by simp [mask,hn]))]
    simp only [filter_mem_eq_inter,univ_inter]
    exact sum_congr rfl fun i hi => by rw [mask,if_pos hi,zsmul_eq_mul,mul_comm]
  rw [hm,← sum_idx S (fun i => v i*(⌊x i⌋:ℝ)),dot_apply,dot_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [subsetVec,Int.fract,mul_sub,sub_add_cancel]

lemma split_integers (ht : 2 ≤ t) (F : Frame n (B*t^17) U l) :
    ∃ e ≤ B*t^9+2*l+1, ∃ W : Vec e, ∀ x : Vec d, ‖x‖ ≤ (2:ℝ)^n →
      ∃ z : Fin e → ℤ, (∀ i, (z i).natAbs ≤ 2^(t^8)) ∧
        Denom.Exact.ev F.weight (mask (exceptional t F) (F.axis x)) = ∑ i, W i*(z i:ℝ) := by
  have hw : (∏ i, (1+(F.width i+1))) ≤ 2^(t^8*(B*t^9)) := by
    rw [show t^8*(B*t^9) = B*t^17 by ring]
    simpa only [show ∀ k : ℕ, 1+(k+1) = 2+k by intro k;omega] using F.product
  obtain ⟨e,W,he,hW⟩ := Extract.split (show 2 ≤ t^8 from ht.trans
    (le_self_pow₀ (by omega) (by decide))) (fun i => F.width i+1) F.weight hw
  refine ⟨e,he,W,?_⟩
  intro x hx
  obtain ⟨z,hz,heq⟩ := hW _ (mask_bound (exceptional t F) (F.bound x hx))
  refine ⟨z,hz,heq.trans ?_⟩
  rw [Denom.Exact.ev]
  exact sum_congr rfl fun i _ => by rw [zsmul_eq_mul,mul_comm]

#print axioms exceptions
#print axioms split_integers
end Cyclic.Orders.NearFour.Exact.Periods
end
