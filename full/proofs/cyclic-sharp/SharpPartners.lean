import SharpPartnersLabels

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.Sharp.Partners
set_option autoImplicit false
variable {p d n : ℕ} [NeZero p] {S : Finset (Z d)} {c : Poly d}
  {A B : Endo p d} {T : Z d →+ Z d}

lemma weight_block (hs : honest p (diff S)) (c : Poly d) (i : Labels S T) :
    weight (coeff p S c T) i = mass c (block S T i.val) := by
  have hsub : block S T i.val ⊆ S := filter_subset _ _
  have h : honest p (diff (block S T i.val)) :=
    fun _ hu => hs _ (sub_subset_sub hsub hsub hu)
  exact (parseval_synth h c).symm

/-- The coefficient weights are precisely the pushforward of Fourier
mass under T. This includes empty images and nontrivial fibres. -/
theorem recover (hs : honest p (diff S)) (c : Poly d) (T : Z d →+ Z d) (W : Finset (Z d)) :
    (∑ i : Labels S T, if i.val ∈ W then weight (coeff p S c T) i else 0) =
      mass c (S.filter fun k => T k ∈ W) := by
  simp only [weight_block hs]
  rw [sum_coe_sort (S.image T) (fun i => if i ∈ W then mass c (block S T i) else 0)]
  let g := fun k => if T k ∈ W then ‖c k‖^2 else 0
  have h := sum_fiberwise_of_maps_to (g := T) (s := S) (t := S.image T)
    (fun _ hk => mem_image_of_mem _ hk) g
  rw [mass,sum_filter]
  apply Eq.trans _ h
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ W
  · rw [if_pos hi,mass,block]
    exact sum_congr rfl fun k hk => (if_pos ((mem_filter.mp hk).2.symm ▸ hi)).symm
  · rw [if_neg hi]
    exact (sum_eq_zero fun k hk => if_neg (by rw [(mem_filter.mp hk).2]; exact hi)).symm

/-- The final fibre step, with no loss except that of the weighted
quadruple theorem. The successive cuts need not split as a product. -/
theorem fibre (h : Weighted) : Fibre := by
  obtain ⟨C,hC⟩ := extract h
  refine ⟨C,?_⟩
  intro n p d _ hn S c A B T hf hs ht hh he
  have hr := decomposition S c ht hh
  have hcount : eps n ≤ count Subtype.val (coeff p S c T) :=
    he.trans (total_bound hr (orthogonal hh))
  obtain ⟨W,hw,hm⟩ := hC hn _ _ Subtype.val_injective (hr.bessel hf) hcount
  rw [recover hs.1 c T W] at hm
  exact ⟨W,hw,hm⟩

#print axioms recover
#print axioms fibre

end Cyclic.Sharp.Partners
end
