import OrdersPromoteExactFourCore

/-! One binary carry. Use two subsets in one covering cell, then
double the smaller side of the resulting relation. Each carry deletes
at least one term at its current level. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {A V : Set G} {J n b : ℕ}

lemma collision (ha : SymmZero A) (hv : SymmZero V) (hc : HalvingCover (sums b A) V J)
    (hb : J+1 ≤ b) (f : Fin (J+1) → G) (hf : ∀ i, f i ∈ A) :
    ∃ s t : Finset (Fin (J+1)), s ≠ t ∧ s.card ≤ t.card ∧
      ((∑ i ∈ t, f i) - ∑ i ∈ s, f i) ∈ sums 2 V := by
  obtain ⟨U,hU,h⟩ := hc
  have he (s : Finset (Fin (J+1))) : ∑ i ∈ s, f i ∈ sums b A :=
    sums_order ha.1 (le_trans (by simpa using card_le_univ s) hb)
      (sums_mem _ _ fun i _ => hf i)
  choose g hg hd using fun s => h _ (he s)
  have hu : U.card < (univ : Finset (Finset (Fin (J+1)))).card := by
    rw [card_univ,Fintype.card_finset,Fintype.card_fin]
    exact hU.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨s,_,t,_,hst,hg'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hu
    (f := g) (fun i _ => hg i)
  have hh := hv.sub (hd t) (hd s)
  rw [hg',sub_sub_sub_cancel_right] at hh
  rcases le_total s.card t.card with hle|hle
  · exact ⟨s,t,hst,hle,hh⟩
  exact ⟨t,s,hst.symm,hle,by simpa using (hv.iter 2).2 _ hh⟩

lemma drop_overlap {ι : Type} (s t : Finset ι) (f : ι → G)
    (hne : s ≠ t) (hle : s.card ≤ t.card) :
    ∃ u v : Finset ι, Disjoint u v ∧ u.card ≤ v.card ∧ 0 < v.card ∧
      (∑ i ∈ t, f i) - ∑ i ∈ s, f i = (∑ i ∈ v, f i) - ∑ i ∈ u, f i := by
  let r := s ∩ t
  have hs : r ⊆ s := inter_subset_left
  have ht : r ⊆ t := inter_subset_right
  refine ⟨s \ r,t \ r,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2
      (mem_inter.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩)
  · rw [card_sdiff_of_subset hs,card_sdiff_of_subset ht];omega
  · rw [card_sdiff_of_subset ht]
    apply Nat.sub_pos_of_lt
    exact lt_of_le_of_ne (card_le_card ht) fun he =>
      hne ((eq_of_subset_of_card_le hs (by omega)).symm.trans (eq_of_subset_of_card_le ht he.ge))
  rw [← sum_sdiff ht,← sum_sdiff hs,add_sub_add_right_eq_sub]

lemma shorten (ha : SymmZero A) (hv : SymmZero V) (hc : HalvingCover (sums b A) V J)
    (hb : J+1 ≤ b) (hn : J < n) {x : G} (hx : x ∈ sums n A) :
    ∃ r < n, ∃ s, r+2*s ≤ n ∧ ∃ y ∈ sums r A, ∃ z ∈ sums s A, ∃ e ∈ sums 2 V,
      x = y + 2 • z + e := by
  let k := J+1
  have hnk : k ≤ n := hn
  have he : sums n A = sums k A + sums (n-k) A := by
    rw [← sums_add,Nat.add_sub_of_le hnk]
  rw [he] at hx
  obtain ⟨w,hw,w',hw',rfl⟩ := hx
  obtain ⟨f,hf,rfl⟩ := (sums_iff _).mp hw
  obtain ⟨s,t,hne,hle,hh⟩ := collision ha hv hc hb f hf
  obtain ⟨u,v,huv,hcuv,hv',he'⟩ := drop_overlap s t f hne hle
  rw [he'] at hh
  let r := univ \ (u ∪ v)
  have hr : r.card + (u.card + v.card) = k := by
    rw [← card_union_of_disjoint huv]
    simpa only [card_univ,Fintype.card_fin] using
      card_sdiff_add_card_eq_card (subset_univ (u ∪ v))
  have h₁ := sums_mem r f (fun i _ => hf i)
  have h₂ := sums_mem u f (fun i _ => hf i)
  refine ⟨r.card+(n-k),by omega,u.card,by omega,_,sums_join h₁ hw',_,h₂,_,hh,?_⟩
  have h₃ : ∑ i ∈ r, f i + (∑ i ∈ u, f i) + ∑ i ∈ v, f i = ∑ i, f i := by
    rw [add_assoc,← sum_union huv]
    exact sum_sdiff (subset_univ _)
  rw [← h₃,two_smul]
  abel

theorem carry (ha : SymmZero A) (hv : SymmZero V) (hc : HalvingCover (sums b A) V J)
    (hb : J+1 ≤ b) {x : G} (hx : x ∈ sums n A) :
    ∃ y ∈ sums J A, ∃ z ∈ sums (n/2) A, ∃ e ∈ sums (2*n) V, x = y + 2 • z + e := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rcases le_or_gt n J with hle|hne
    · exact ⟨x,sums_order ha.1 hle hx,0,sums_null ha.1 _,0,sums_null hv.1 _,by simp⟩
    obtain ⟨r,hr,s,hs,a,h₁,c,h₂,e,h₃,rfl⟩ := shorten ha hv hc hb hne hx
    obtain ⟨y,hy,z,hz,e',he,rfl⟩ := ih r hr h₁
    exact ⟨y,hy,z+c,sums_order ha.1 (by omega : r/2+s ≤ n/2) (sums_join hz h₂),
      e'+e,sums_order hv.1 (by omega : 2*r+2 ≤ 2*n) (sums_join he h₃),
      by rw [smul_add];abel⟩

#print axioms carry
end Cyclic.Orders.NearFour.Exact.Halve
end
