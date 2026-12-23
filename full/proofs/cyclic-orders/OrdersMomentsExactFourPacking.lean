import OrdersMomentsExactFourRank

/-! Radix packing by descending residue classes. At each step extend a
basis only by the rank lost on the selected class. This charges a row's
length once and avoids a determinant estimate altogether. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

variable {d b N : ℕ} {X Y : Type}

def Small (b N : ℕ) (f : X → Z d) :=
  ∀ x y i, (f x i - f y i).natAbs < b^N

structure Marker (b : ℕ) (V : Submodule ℚ (Q d)) (Y : Type) where
  space : Finset Y → Submodule ℚ (Q d)
  mono : Monotone space
  mark : ∀ z : Z d, rat d z ∈ V → ∀ N, (∀ i, (z i).natAbs < b^N) →
    ∃ T, T.card ≤ N ∧ rat d z ∈ space T

variable {V : Submodule ℚ (Q d)} (M : Marker b V Y)

lemma Marker.extend {f : X → Z d} (hf : Small b N f) (hV : hull f ≤ V)
    {W : Submodule ℚ (Q d)} (hw : W ≤ hull f) {T : Finset Y} (ht : W ≤ M.space T) :
    ∃ T', hull f ≤ M.space T' ∧
      T'.card ≤ T.card + (finrank ℚ (hull f) - finrank ℚ W)*N := by
  generalize hn : finrank ℚ (hull f) - finrank ℚ W = n
  induction n using Nat.strong_induction_on generalizing W T with
  | h n ih =>
    by_cases he : hull f ≤ W
    · exact ⟨T,he.trans ht,by omega⟩
    have hex : ∃ x y, rat d (f x-f y) ∉ W := by
      by_contra! hc
      apply he
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨t,rfl⟩
      exact hc _ _
    obtain ⟨x,y,hx⟩ := hex
    obtain ⟨U,hu,hm⟩ := M.mark _ (hV (hull_mem f x y)) N (hf x y)
    let W' := W ⊔ Submodule.span ℚ {rat d (f x-f y)}
    have hv : W' ≤ hull f := sup_le hw ((Submodule.span_singleton_le_iff_mem _ _).mpr (hull_mem f x y))
    have hl : W < W' := lt_of_le_of_ne le_sup_left fun e => hx (e.symm ▸
      (show rat d (f x-f y) ∈ W' from
        (show Submodule.span ℚ {rat d (f x-f y)} ≤ W' from le_sup_right)
          (Submodule.mem_span_singleton_self _)))
    have hr := Submodule.finrank_lt_finrank_of_lt hl
    have hr' := Submodule.finrank_mono hv
    have hs : W' ≤ M.space (T∪U) := sup_le (ht.trans (M.mono subset_union_left))
      (((Submodule.span_singleton_le_iff_mem _ _).mpr hm).trans (M.mono subset_union_right))
    have hp : finrank ℚ (hull f) - finrank ℚ W' < n := by omega
    obtain ⟨D,hD,hc⟩ := ih _ hp hv hs rfl
    refine ⟨D,hD,hc.trans ?_⟩
    have hh := Nat.mul_le_mul_right N hp
    rw [Nat.succ_mul] at hh
    have := card_union_le T U
    omega

variable [Fintype X] [Nonempty X]

lemma shrink (hb : 1 ≤ b) {f : X → Z d} (hi : Function.Injective f) (hf : Small b (N+1) f) :
    ∃ (s : Finset X), s.Nonempty ∧ Fintype.card X ≤ b^(finrank ℚ (hull f)) * s.card ∧
      ∃ g : ↥s → Z d, Function.Injective g ∧ Small b N g ∧ hull g ≤ hull f := by
  have : NeZero b := ⟨by omega⟩
  obtain ⟨t,q,he⟩ := fibers hb f
  obtain ⟨y,hy⟩ := large_class t
  let s := univ.filter (fun x => t x = y)
  have hc : Fintype.card X ≤ b^(finrank ℚ (hull f)) * s.card := by
    simpa only [s,Fintype.card_subtype,Fintype.card_fun,Fintype.card_fin] using hy
  have hne : s.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at hc; exact Nat.not_lt_of_ge hc Fintype.card_pos))
  let g : ↥s → Z d := fun x => q x
  have hxy (x z : ↥s) : f x - f z = (b:ℤ) • (g x-g z) :=
    he _ _ ((mem_filter.mp x.2).2.trans (mem_filter.mp z.2).2.symm)
  refine ⟨s,hne,hc,g,?_,?_,?_⟩
  · intro x z hxz
    exact Subtype.ext (hi (sub_eq_zero.mp (by rw [hxy,hxz,sub_self,smul_zero])))
  · intro x z i
    have h : ((f x-f z) i).natAbs < b^(N+1) := hf _ _ _
    rw [hxy,Pi.smul_apply,smul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast,pow_succ'] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x,z⟩,rfl⟩
    have h := hull_mem f x z
    rw [hxy,map_smul,← Int.cast_smul_eq_zsmul ℚ] at h
    exact (Submodule.smul_mem_iff _ (by exact_mod_cast (show (b:ℤ) ≠ 0 by omega) :
      ((b:ℤ):ℚ) ≠ 0)).mp h

theorem Marker.pack (hb : 1 ≤ b) {f : X → Z d} (hi : Function.Injective f)
    (hf : Small b N f) (hV : hull f ≤ V) :
    ∃ T, hull f ≤ M.space T ∧ Fintype.card X * b^T.card ≤ b^((N+1)*finrank ℚ (hull f)) := by
  induction N generalizing X with
  | zero =>
    have hz (x y) : f x = f y := by
      ext i
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (by simpa using hf x y i))))
    have : Subsingleton X := ⟨fun x y => hi (hz x y)⟩
    refine ⟨∅,Submodule.span_le.mpr ?_,?_⟩
    · rintro _ ⟨t,rfl⟩
      simp [hz t.1 t.2]
    · rw [card_empty,pow_zero,mul_one]
      exact Fintype.card_le_one_iff_subsingleton.mpr this |>.trans (Nat.one_le_pow _ _ hb)
  | succ N ih =>
    obtain ⟨s,hs,hx,g,hg,hg',hv⟩ := shrink hb hi hf
    have : Nonempty ↥s := hs.to_subtype
    obtain ⟨T,ht,hcost⟩ := ih hg hg' (hv.trans hV)
    obtain ⟨T',ht',hb'⟩ := M.extend hf hV hv ht
    rw [Fintype.card_coe] at hcost
    have hr := Submodule.finrank_mono hv
    refine ⟨T',ht',?_⟩
    set r := finrank ℚ (hull f)
    set j := finrank ℚ (hull g)
    calc
      _ ≤ (b^r*s.card) * b^(T.card + (r-j)*(N+1)) :=
        Nat.mul_le_mul hx (Nat.pow_le_pow_right hb hb')
      _ = b^r * (s.card * b^T.card) * b^((r-j)*(N+1)) := by rw [pow_add];ring
      _ ≤ b^r * b^((N+1)*j) * b^((r-j)*(N+1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcost)
      _ = _ := by
        rw [← pow_add,← pow_add,Nat.sub_mul,show r+(N+1)*j+(r*(N+1)-j*(N+1)) = (N+1+1)*r by
          rw [mul_comm (N+1) j,add_assoc, Nat.add_sub_of_le (Nat.mul_le_mul_right (N+1) hr)];ring]

#print axioms Marker.pack
end Saturate
end Cyclic.Orders.NearFour.Exact
end
