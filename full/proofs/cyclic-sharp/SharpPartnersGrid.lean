import SharpPartnersClock
import GowersOrthogonality

noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Sparse Filter Topology
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {r p : ℕ}

namespace Clock
open Finset Counting

lemma gap_integer (n : ℤ) : 1/2 ≤ gap n := by
  have ht := gap_add 0 n
  rw [zero_add] at ht
  rw [ht]
  by_contra! h
  obtain ⟨k,hk⟩ := gap_lt.mp h
  rw [abs_lt] at hk
  have h₁ : (0:ℝ) < k := by linarith
  have h₂ : (k:ℝ) < 1 := by linarith
  have h₁' : 0 < k := by exact_mod_cast h₁
  have h₂' : k < 1 := by exact_mod_cast h₂
  omega

lemma interval {a b : ℝ} (h : a ≤ b) :
    ((Icc ⌊a⌋ ⌊b⌋).card:ℝ) ≤ b - a + 2 := by
  have hab := Int.floor_mono h
  have he := congrArg (Int.cast (R := ℝ)) (Int.card_Icc_of_le ⌊a⌋ ⌊b⌋ (by omega))
  push_cast at he
  linarith [Int.floor_le b,Int.lt_floor_add_one a]

variable [NeZero p] {a δ : ℝ} {k : ℤ}

/-- For nonzero speed modulo p the numerator of the displacement from a
cut determines the sample. Only integers in a short interval can arise. -/
lemma grid_card (hp : Nat.Prime p) (ha : (p:ℝ) * a = k) (hk : (k : ZMod p) ≠ 0)
    (hd : 0 < δ) :
    ((univ.filter (fun x : ZMod p => gap (x.val*a) < δ)).card:ℝ) ≤ 2 * δ * p + 2 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let S := univ.filter (fun x : ZMod p => gap (x.val*a) < δ)
  let l := (-(δ:ℝ)-1/2) * p
  let u := (δ-1/2) * p
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hle : l ≤ u := mul_le_mul_of_nonneg_right (by linarith) hpos.le
  have ht (x : S) := gap_lt.mp (mem_filter.mp x.property).2
  choose n hn using ht
  let b := fun x : S => (x.val.val:ℤ) * k - n x * p
  have cast_b (x : S) : (b x:ZMod p) = x.val * (k:ZMod p) := by
    simp only [b,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,
      sub_zero,ZMod.natCast_zmod_val]
  have bounds (x : S) : b x ∈ Icc ⌊l⌋ ⌊u⌋ := by
    have he : (b x:ℝ) = (x.val.val * a - n x) * p := by
      simp only [b,Int.cast_sub,Int.cast_mul,Int.cast_natCast,← ha]
      ring
    have h := abs_lt.mp (hn x)
    have h₁ : l ≤ (b x:ℝ) := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have h₂ : (b x:ℝ) ≤ u := by
      rw [he]
      exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
    simpa only [mem_Icc,Int.floor_intCast] using And.intro (Int.floor_mono h₁) (Int.floor_mono h₂)
  let f : S → ↥(Icc ⌊l⌋ ⌊u⌋) := fun x => ⟨b x,bounds x⟩
  have hf : Function.Injective f := by
    intro x y he
    have h : b x = b y := congrArg Subtype.val he
    have h' := congrArg (Int.cast (R := ZMod p)) h
    rw [cast_b,cast_b] at h'
    exact Subtype.ext (mul_right_cancel₀ hk h')
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  apply (Nat.cast_le (α := ℝ) |>.mpr hc).trans
  apply (interval hle).trans_eq
  unfold u l
  ring

theorem grid (hp : Nat.Prime p) (ha : ∃ k : ℤ, (p:ℝ) * a = k)
    (hd : 0 < δ) (ht : δ ≤ 1/2) (hlarge : 1 ≤ δ*p) :
    Cube.pr (fun x : ZMod p => gap (x.val*a) < δ) ≤ 4 * δ := by
  obtain ⟨k,hk⟩ := ha
  by_cases h : (k : ZMod p) = 0
  · obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h
    have he : a = (m:ℝ) := by
      rw [hm,Int.cast_mul,Int.cast_natCast] at hk
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℝ) ≠ 0) hk
    have hgood (x : ZMod p) : ¬gap (x.val*a) < δ := by
      rw [he,← Int.cast_natCast,← Int.cast_mul]
      exact not_lt.mpr (ht.trans (gap_integer _))
    simp only [Gowers.pr_expect,hgood,if_false,Fintype.expect_const]
    positivity
  · rw [Cube.pr_le,Counting.size,ZMod.card]
    refine (grid_card hp hk h hd).trans ?_
    linarith

#print axioms grid
end Clock

end Cyclic.Sharp.Obstruction
end
