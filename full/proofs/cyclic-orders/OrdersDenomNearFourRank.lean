import OrdersDenomNearFourQuot

/-! The short-relation quotient has linear dimension. Independent
projected axes give distinct sums of actual columns in a large box. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Anchor
open Finset Module
open scoped Classical
set_option autoImplicit false

variable {m d n r : ℕ} {u : Fin m → Z d} {S : Finset (Z d)}

def cut (n : ℕ) := 2^(60*n)

def unit (i : Fin m) : Z m := Pi.single i 1

lemma unit_read (u : Fin m → Z d) (i : Fin m) : read u (unit i) = u i := by
  simp [unit,read_apply,Pi.single_apply,ite_smul]

lemma decompose (z : Z m) : ∑ i, z i • unit i = z := by
  ext j
  simp [Finset.sum_apply,unit,Pi.single_apply,mul_ite]

lemma span_bound (u : Fin m → Z d) (p : ℕ) :
    Submodule.span ℝ ((lattice u p) : Set (E u p)) ≤
      Submodule.span ℝ (Set.range (fun i => project u p (unit i))) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  rw [← decompose z,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma projected_free (hn : 2 ≤ n) (hr : r ≤ 16*n^2) {v : Fin r → Fin m}
    (hi : LinearIndependent ℝ (fun i => project u (cut n) (unit (v i)))) :
    Free (2^n) (u ∘ v) := by
  intro x y he
  let z := input (2^n) x - input (2^n) y
  have hz : ∀ i, (z i).natAbs ≤ 2^n := by
    intro i
    simp only [z,Pi.sub_apply,input]
    omega
  let w := read (unit ∘ v) z
  have hw : read u w = 0 := by
    change read (u ∘ v) (input (2^n) x) = read (u ∘ v) (input (2^n) y) at he
    have hzero : read (u ∘ v) z = 0 := by rw [show z = _ - _ by rfl,map_sub,he,sub_self]
    unfold w
    rw [read_apply (unit ∘ v),map_sum]
    simp only [map_zsmul,Function.comp_apply,unit_read]
    simpa only [read_apply,Function.comp_apply] using hzero
  have hs : ∀ i, (w i).natAbs ≤ cut n := by
    intro i
    have h (j : Fin r) (a : Fin m) : ((unit ∘ v) j a).natAbs ≤ 1 := by
      simp [unit,Pi.single_apply]; split <;> simp
    refine (read_bound h hz i).trans ?_
    rw [Nat.mul_one]
    refine (Nat.mul_le_mul_right _ (msize hn hr)).trans ?_
    rw [← pow_add,cut]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : ∑ i, (z i:ℝ) • project u (cut n) (unit (v i)) = 0 := by
    simpa only [w,read_apply,map_sum,map_zsmul,Function.comp_apply,Int.cast_smul_eq_zsmul] using
      kill hw hs
  have ht := Fintype.linearIndependent_iff.mp hi (fun i => (z i:ℝ)) hsum
  ext i
  have hzi : z i = 0 := Int.cast_eq_zero.mp (ht i)
  exact Int.ofNat_inj.mp (sub_eq_zero.mp hzi)

theorem rank_bound (hn : 2 ≤ n) (hd : d ≤ n) (h : Frame n S u) :
    finrank ℝ (Submodule.span ℝ ((lattice u (cut n)) : Set (E u (cut n)))) ≤ 7*n := by
  let f := fun i => project u (cut n) (unit i)
  obtain ⟨ι,a,ha,he,hi⟩ := exists_linearIndependent' ℝ f
  let _ := hi.finite
  let _ := Fintype.ofFinite ι
  let r := Fintype.card ι
  let e := (Fintype.equivFin ι).symm
  have hr : r ≤ m := (Fintype.card_le_of_injective a ha).trans_eq (Fintype.card_fin _)
  have hfree := projected_free (u := u) (v := a ∘ e) hn (hr.trans h.size)
    (hi.comp e e.injective)
  have hc := free_count hn hd (hr.trans h.size) le_rfl (fun i => h.bound _) hfree
  have hr' : n*r ≤ 7*n^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans hc
  refine (Submodule.finrank_mono (span_bound u (cut n))).trans ?_
  change finrank ℝ (Submodule.span ℝ (Set.range f)) ≤ 7*n
  rw [← he,finrank_span_eq_card hi]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  exact hr'.trans_eq (by ring)

#print axioms rank_bound
end Cyclic.Orders.NearFour.Anchor
end
