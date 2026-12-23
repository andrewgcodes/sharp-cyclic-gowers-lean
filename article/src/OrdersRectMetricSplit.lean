import OrdersRectMetricBounds

/-! Split one short vector along two tag-difference spaces. Although
the readout has arbitrary height, each selected generator is an actual
difference of rows with bounded entries. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Short Finset
open scoped Classical
set_option autoImplicit false

variable {I J H : Type} {d e r n L : ℕ}

def splitBits (L : ℕ) := (L^6)^5
lemma split_ge (L : ℕ) : L ≤ splitBits L :=
  (Nat.le_self_pow (by decide : 6 ≠ 0) L).trans (Nat.le_self_pow (by decide) _)

lemma split (hL : 2 ≤ L) (he : e ≤ L) (v : I → Q e) (w : J → Q e)
    (hv : ∀ i, SmallVec (2^L) (v i)) (hw : ∀ i, SmallVec (2^L) (w i))
    (M : Q e →ₗ[ℚ] Row r H (Q d)) (hm : ∀ j z, SmallVec (2^L) (M (w j) z))
    {x : Q e} (hx : x ∈ Submodule.span ℚ (Set.range v) ⊔ Submodule.span ℚ (Set.range w))
    (hs : SmallVec (2^L) x) :
    ∃ a b, M x = a + b ∧ a ∈ Submodule.span ℚ (Set.range (M ∘ v)) ∧
      b ∈ Submodule.span ℚ (Set.range (M ∘ w)) ∧ ∀ z, SmallVec (2^(splitBits L)) (b z) := by
  let f := Sum.elim v w
  let g : I ⊕ J → Row r H (Q d) := Sum.elim (fun _ => 0) (M ∘ w)
  have hf : ∀ i, SmallVec (2^L) (f i) := by rintro (i|i); exact hv i; exact hw i
  have hx' : x ∈ Submodule.span ℚ (Set.range f) := by
    refine (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_) :
      Submodule.span ℚ (Set.range v) ⊔ Submodule.span ℚ (Set.range w) ≤
        Submodule.span ℚ (Set.range f)) hx
    · rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨Sum.inl i,rfl⟩
    · rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨Sum.inr i,rfl⟩
  obtain ⟨k,hk,j,_,_,hc⟩ := short_basis_bits f hL he hf
  obtain ⟨c,hc,hsum⟩ := hc x hx' hs
  let b := ∑ i, c i • g (j i)
  refine ⟨M x - b,b,(sub_add_cancel _ _).symm,?_,?_,?_⟩
  · have h (i : I ⊕ J) : M (f i) - g i ∈ Submodule.span ℚ (Set.range (M ∘ v)) := by
      cases i with
      | inl i =>
        rw [show g (Sum.inl i) = 0 from rfl,sub_zero]
        exact Submodule.subset_span ⟨i,rfl⟩
      | inr i =>
        change M (w i) - M (w i) ∈ _
        rw [sub_self]; exact Submodule.zero_mem _
    rw [← hsum,map_sum]
    unfold b
    simp only [map_smul,← sum_sub_distrib,←smul_sub]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h (j i))
  · have h (i : I ⊕ J) : g i ∈ Submodule.span ℚ (Set.range (M ∘ w)) := by
      cases i with
      | inl _ => exact Submodule.zero_mem _
      | inr i => exact Submodule.subset_span ⟨i,rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h (j i))
  · intro z
    have h (i : I ⊕ J) : SmallVec (2^L) (g i z) := by
      cases i with
      | inl _ => exact (Network.RankBound.standard _).mp (box_zero (by positivity) _)
      | inr i => exact hm _ _
    have hl : L ≤ L^6 := Nat.le_self_pow (by decide) _
    unfold b
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact Network.RankBound.std_combo (hL.trans hl) (hk.trans (he.trans hl)) hc _
      (fun i => (h (j i)).bits_mono hl)

def Diff (k : H → Idx n) := {p : H × H // k p.1 = k p.2}

def diff {U : Type} [AddCommGroup U] (Y : H → U) (k : H → Idx n) (i : Diff k) :=
  Y i.val.1 - Y i.val.2

lemma split_fibres (hL : 2 ≤ L) (he : e ≤ L) {Y : H → Q e}
    (hy : ∀ i, SmallVec (2^L) (Y i)) {F : H → Row r H (Q d)}
    (hf : ∀ i z, SmallVec (2^L) (F i z)) (M : Q e →ₗ[ℚ] Row r H (Q d))
    (hM : ∀ i, F i = M (Y i)) {k k' : H → Idx n} {x : Q e}
    (hx : x ∈ fibres Y k ⊔ fibres Y k') (hs : SmallVec (2^(L+L+1)) x) :
    ∃ a b, M x = a + b ∧ a ∈ fibres F k ∧ b ∈ fibres F k' ∧
      ∀ z, SmallVec (2^(splitBits (L+L+1))) (b z) := by
  have hd (t : H → Idx n) (i : Diff t) : SmallVec (2^(L+L+1)) (diff Y t i) :=
    small_sub (hy _) (hy _)
  have h (t : H → Idx n) : M ∘ diff Y t = diff F t := by
    funext i
    simp only [Function.comp_apply,diff,hM,map_sub]
  have hm (i : Diff k') (z) : SmallVec (2^(L+L+1)) (M (diff Y k' i) z) := by
    rw [← Function.comp_apply (f := M),h]
    exact small_sub (hf _ _) (hf _ _)
  have ha := split (L := L+L+1) (by omega) (by omega : e ≤ L+L+1) _
    _ (hd k) (hd k') M hm hx hs
  rw [h,h] at ha
  exact ha

#print axioms split_fibres
end Cyclic.Orders.Rect.Metric
end
