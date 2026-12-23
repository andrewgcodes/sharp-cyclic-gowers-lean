import OrdersReturnExactFourDefs
import OrdersReturnProb
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! Dyadic refinement by a volume bound in the actual linear image.
The ambient number of simultaneous observations is unrestricted. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
namespace RowProof
variable {n m d L l t A p r : ℕ} {X I V : Type}

open Module

section Packing
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma one_net (S : Finset V) (h : ∀ v ∈ S, ‖v‖ ≤ 2) :
    ∃ T : Finset V, T.card ≤ 2^(3*finrank ℝ V) ∧ ∀ v ∈ S, ∃ w ∈ T, ‖v-w‖ ≤ 1 := by
  let Sep := fun A : Finset V => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ ‖x-y‖
  have he : (S.powerset.filter Sep).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Sep]⟩⟩
  obtain ⟨T,ht,hmax⟩ := exists_max_image _ Finset.card he
  obtain ⟨hs,hd⟩ := mem_filter.mp ht
  have ht' := mem_powerset.mp hs
  refine ⟨T,(Besicovitch.card_le_of_separated T (fun _ hx => h _ (ht' hx)) hd).trans ?_,?_⟩
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  intro v hv
  by_contra! hbad
  have hnot : v ∉ T := by
    intro ht
    have hlt := hbad _ ht
    norm_num at hlt
  have hv' : Sep (insert v T) := by
    intro x hx y hy hne
    by_cases h₁ : x = v
    · subst x
      exact (hbad y ((mem_insert.mp hy).resolve_left (Ne.symm hne))).le
    have hx' := (mem_insert.mp hx).resolve_left h₁
    by_cases h₂ : y = v
    · subst y
      rw [norm_sub_rev]
      exact (hbad x hx').le
    exact hd x hx' y ((mem_insert.mp hy).resolve_left h₂) hne
  have hlt := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv ht'),hv'⟩)
  rw [card_insert_of_notMem hnot] at hlt
  omega

variable [Fintype X] [Nonempty X]

lemma refine_cell (f : X → V) (c : V) {δ : ℝ} (hd : 0 < δ)
    (E : X → Prop) (hE : eps n ≤ pr E) (h : ∀ x, E x → ‖f x - c‖ ≤ 2*δ) :
    ∃ c' : V, eps (n + 3*finrank ℝ V) ≤ pr (fun x => E x ∧ ‖f x-c'‖ ≤ δ) := by
  let g x := δ⁻¹ • (f x - c)
  let S := (univ.filter E).image g
  have hs : ∀ v ∈ S, ‖v‖ ≤ 2 := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [show g x = δ⁻¹ • (f x - c) from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd,mul_comm]
    exact h _ (mem_filter.mp hx).2
  obtain ⟨T,hT,hnet⟩ := one_net S hs
  have hcard : Fintype.card ↥T ≤ Fintype.card (Fin (2^(3*finrank ℝ V))) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact hT
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨x₀,hx₀⟩ := Cube.pr_exists ((eps_pos n).trans_le hE)
  have hg (x) (hx : E x) : ∃ u : ↥T, ‖g x - u.val‖ ≤ 1 := by
    obtain ⟨w,hw,he⟩ := hnet (g x) (mem_image_of_mem g (mem_filter.mpr ⟨mem_univ _,hx⟩))
    exact ⟨⟨w,hw⟩,he⟩
  have : Nonempty ↥T := ⟨(hg _ hx₀).choose⟩
  choose! u hu using hg
  obtain ⟨j,hj⟩ := Return.pigeon E (fun x => e (u x)) hE
  obtain ⟨z,_,hz⟩ := Cube.pr_exists ((eps_pos _).trans_le hj)
  refine ⟨c + δ • (u z).val,hj.trans (pr_mono ?_)⟩
  rintro x ⟨hx,he⟩
  refine ⟨hx,?_⟩
  have hdiff : f x - (c + δ • (u z).val) = δ • (g x - (u x).val) := by
    rw [e.injective (he.trans hz.symm),smul_sub,show g x = δ⁻¹ • (f x-c) from rfl,smul_inv_smul₀ hd.ne',
      sub_add_eq_sub_sub]
  rw [hdiff,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  exact mul_le_of_le_one_right hd.le (hu x hx)

lemma one_ball (f : X → V) {δ : ℝ} (hd : 0 < δ) (E : X → Prop) (hE : eps n ≤ pr E)
    (m : ℕ) (hf : ∀ x, E x → ‖f x‖ ≤ 2^m * δ) :
    ∃ c : V, eps (n + 3*finrank ℝ V*m) ≤ pr (fun x => E x ∧ ‖f x - c‖ ≤ δ) := by
  induction m generalizing δ with
  | zero =>
    refine ⟨0,?_⟩
    rw [mul_zero,add_zero]
    exact hE.trans (pr_mono fun x hx => ⟨hx,by simpa using hf x hx⟩)
  | succ m ih =>
    have hb : ∀ x, E x → ‖f x‖ ≤ 2^m * (2*δ) := by
      intro x hx
      rw [← mul_assoc,← pow_succ]
      exact hf x hx
    obtain ⟨c,hc⟩ := ih (by positivity) hb
    obtain ⟨w,hw⟩ := refine_cell f c hd _ hc (fun _ hx => hx.2)
    rw [mul_add,mul_one,← add_assoc]
    exact ⟨w,hw.trans (pr_mono fun _ hx => ⟨hx.1.1,hx.2⟩)⟩

end Packing
#print axioms one_ball
end RowProof
end Cyclic.Orders.NearFour.Exact
end
