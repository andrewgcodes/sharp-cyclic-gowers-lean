import SharpShortWindowDefs

/-! A closed quarter interval gives density at least one quarter.
For odd periods the support of its normalized autocorrelation is
strictly inside the centered quarter interval. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction.Window
open Finset Coord
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [NeZero p]

lemma mem_I (x : ZMod p) : x ∈ I p ↔ x.val ≤ p/4 := by simp [I]

lemma card_I (p : ℕ) [NeZero p] : (I p).card = p/4 + 1 := by
  let S := range (p/4+1)
  let f := fun n : ℕ => (n : ZMod p)
  have hv (n) (hn : n ∈ S) : (f n).val = n := by
    have := mem_range.mp hn
    have := NeZero.pos p
    exact ZMod.val_natCast_of_lt (by omega)
  have hi : Set.InjOn f (↑S : Set ℕ) := by
    intro a ha b hb he
    have hh := congrArg ZMod.val he
    rwa [hv a ha,hv b hb] at hh
  have he : I p = S.image f := by
    ext x
    rw [mem_I,mem_image]
    exact ⟨fun h => ⟨x.val,mem_range.mpr (by omega),ZMod.natCast_zmod_val x⟩,
      by rintro ⟨n,hn,rfl⟩; rw [hv n hn]; have := mem_range.mp hn; omega⟩
  rw [he,card_image_of_injOn hi,card_range]

lemma density_eq (p : ℕ) [NeZero p] : density p = ((I p).card:ℝ) / p := by
  rw [density,Fintype.expect_eq_sum_div_card,ZMod.card]
  simp only [cut,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

lemma density_lower (p : ℕ) [NeZero p] : 1/4 ≤ density p := by
  rw [density_eq,card_I,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
  have h : (p:ℝ) ≤ 4 * ↑(p/4+1) := by exact_mod_cast (show p ≤ 4 * (p/4+1) by omega)
  linarith

lemma density_pos (p : ℕ) [NeZero p] : 0 < density p :=
  (by norm_num : (0:ℝ) < 1/4).trans_le (density_lower _)

lemma cut_nonneg (x : ZMod p) : 0 ≤ cut x := by unfold cut; split <;> norm_num
lemma cut_le (x : ZMod p) : cut x ≤ 1 := by unfold cut; split <;> norm_num

lemma w_nonneg (t : ZMod p) : 0 ≤ w t :=
  div_nonneg (expect_nonneg fun _ _ => mul_nonneg (cut_nonneg _) (cut_nonneg _))
    (density_pos _).le

lemma w_le (t : ZMod p) : w t ≤ 1 := by
  rw [w,div_le_one (density_pos _)]
  exact expect_le_expect fun _ _ => mul_le_of_le_one_right (cut_nonneg _) (cut_le _)

lemma w_zero (p : ℕ) [NeZero p] : w (0 : ZMod p) = 1 := by
  have he (x : ZMod p) : cut x * cut (x+0) = cut x := by
    rw [add_zero,cut]
    split <;> simp
  simp only [w,he]
  exact div_self (density_pos _).ne'

lemma w_card (t : ZMod p) :
    w t = ((I p).filter (fun x => x+t ∈ I p)).card / ((I p).card:ℝ) := by
  have he (x : ZMod p) : cut x * cut (x+t) =
      if x ∈ I p then (if x+t ∈ I p then (1:ℝ) else 0) else 0 := by
    simp only [cut,ite_mul,one_mul,zero_mul]
  simp only [w,he,Fintype.expect_eq_sum_div_card,ZMod.card,density_eq]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact div_div_div_cancel_right₀ (by exact_mod_cast (NeZero.ne p)) _ _

lemma support {t : ZMod p} (ht : w t ≠ 0) : ∃ x ∈ I p, x+t ∈ I p := by
  by_contra! h
  have he : (I p).filter (fun x => x+t ∈ I p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  rw [w_card,he,card_empty,Nat.cast_zero,zero_div] at ht
  exact ht rfl

theorem centered_small (hp : Odd p) (x : ZMod p) {a : ℝ} {k : ℤ}
    (hk : (p:ℝ)*a = k) (hw : w ((k:ZMod p)*x) ≠ 0) :
    |(x.val:ℝ)*a - (⌊(x.val:ℝ)*a + 1/2⌋:ℝ)| < 1/4 := by
  obtain ⟨u,hu,hv⟩ := support hw
  let v := u+(k:ZMod p)*x
  have he : (p:ℤ) ∣ k*(x.val:ℤ) - ((v.val:ℤ) - u.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [v]
  obtain ⟨z,hz⟩ := he
  have eq : (x.val:ℝ)*a*(p:ℝ) - z*p = (v.val:ℝ)-u.val := by
    have hh : (k:ℝ)*x.val - ((v.val:ℝ)-u.val) = (p:ℝ)*z := by exact_mod_cast hz
    rw [← hk] at hh
    linarith
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
  have hu' : (4:ℝ)*u.val < p := by
    have hu'' := (mem_I _).mp hu
    obtain ⟨l,hl⟩ := hp
    exact_mod_cast (show 4*u.val < p by omega)
  have hv' : (4:ℝ)*v.val < p := by
    have hv'' : v.val ≤ p/4 := (mem_I _).mp hv
    obtain ⟨l,hl⟩ := hp
    exact_mod_cast (show 4*v.val < p by omega)
  have h : |(x.val:ℝ)*a - z| < 1/4 := by
    apply lt_of_mul_lt_mul_right _ hp'.le
    rw [← abs_of_pos hp',← abs_mul,abs_lt,abs_of_pos hp']
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) u.val,Nat.cast_nonneg (α := ℝ) v.val]
  have hz' : ⌊(x.val:ℝ)*a + 1/2⌋ = z := by
    rw [Int.floor_eq_iff]
    rw [abs_lt] at h
    constructor <;> linarith
  rwa [hz']

#print axioms density_lower
#print axioms w_card
#print axioms centered_small
end Cyclic.Sharp.Obstruction.Window
end
