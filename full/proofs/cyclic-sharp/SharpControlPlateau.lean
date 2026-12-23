import SharpObstructionDefs
import ControlPeriod

/-!
# A cutoff for a full block of consecutive representatives

The clock is one on the interior and tapers linearly at each end.
Only two short intervals can contribute to the mean approximation error.
-/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Control.Period Finset
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
variable {B : ℝ} {p : ℕ}

def plateau (B t : ℝ) := min 1 (min (B*t) (B*(1-t)))

lemma plateau_unit (hB : 0 ≤ B) {t : ℝ} (ht : t ∈ UnitI) :
    plateau B t ∈ UnitI :=
  ⟨le_min zero_le_one (le_min (mul_nonneg hB ht.1) (mul_nonneg hB (sub_nonneg.mpr ht.2))),
    min_le_left _ _⟩

theorem plateau_cut (hB : 0 ≤ B) : Cut B (plateau B) := by
  refine ⟨hB,?_,?_,?_,?_⟩
  · intro s hs
    rw [Real.norm_of_nonneg (plateau_unit hB hs).1]
    exact (plateau_unit hB hs).2
  · intro s t _ _
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
    · rw [sub_self,abs_zero];positivity
    · rw [← mul_sub,abs_mul,abs_of_nonneg hB]
    rw [← mul_sub,abs_mul,abs_of_nonneg hB,sub_sub_sub_cancel_left,abs_sub_comm]
  · simp [plateau,hB]
  simp [plateau,hB]

variable [NeZero p]

lemma near_end (a : ZMod p → ℕ) (ha : Function.Injective a) (hB : 0 < B) (hp : B ≤ p) :
    (𝔼 x : ZMod p, if (a x : ℝ) < p/B then (1:ℝ) else 0) ≤ 2/B := by
  let m := ⌈(p:ℝ)/B⌉₊
  let S := univ.filter (fun x => (a x : ℝ) < p/B)
  have hS : S.card ≤ m := by
    have he : Set.MapsTo a S (range m) := fun _ hx =>
      mem_range.mpr (Nat.lt_ceil.mpr (mem_filter.mp hx).2)
    exact (card_le_card_of_injOn a he ha.injOn).trans_eq (card_range _)
  have hpos : 0 < (p:ℝ) := hB.trans_le hp
  have hceil : (m:ℝ) ≤ p/B + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  rw [expect_eq_sum_div_card,sum_boole,card_univ,ZMod.card,div_le_iff₀ hpos]
  calc
    _ ≤ (m:ℝ) := Nat.cast_le.mpr hS
    _ ≤ p/B + 1 := hceil
    _ ≤ 2/B * p := by
      have he : 1 ≤ p/B := (le_div_iff₀ hB).mpr (by rwa [one_mul])
      linarith [show (2:ℝ)/B*p = p/B + p/B by ring]

lemma plateau_interior {x : ZMod p} (hB : 0 < B)
    (ha : (p:ℝ)/B ≤ x.val) (hb : (p:ℝ)/B ≤ ((p-x.val:ℕ):ℝ)) :
    plateau B (x.val/p) = 1 := by
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Nat.cast_sub x.val_lt.le] at hb
  apply min_eq_left
  apply le_min
  · rw [← mul_div_assoc,le_div_iff₀ hpos,one_mul,mul_comm]
    exact (div_le_iff₀ hB).mp ha
  rw [show 1-(x.val:ℝ)/p = (p-x.val:ℝ)/p by field_simp,
    ← mul_div_assoc,le_div_iff₀ hpos,one_mul,mul_comm]
  exact (div_le_iff₀ hB).mp hb

theorem plateau_mean (hB : 0 < B) (hp : B ≤ p) :
    (𝔼 x : ZMod p, |1 - plateau B (x.val/p)|) ≤ 4/B := by
  let a := fun x : ZMod p => if (x.val:ℝ) < p/B then (1:ℝ) else 0
  let b := fun x : ZMod p => if ((p-x.val:ℕ):ℝ) < p/B then (1:ℝ) else 0
  have ha : (𝔼 x, a x) ≤ 2/B := near_end _ (ZMod.val_injective p) hB hp
  have hb : (𝔼 x, b x) ≤ 2/B := near_end (fun x => p-x.val)
    (fun x y he => ZMod.val_injective _ (by dsimp only at he;have := x.val_lt;have := y.val_lt;omega)) hB hp
  have he (x : ZMod p) : |1 - plateau B (x.val/p)| ≤ a x + b x := by
    have ht : (x.val:ℝ)/p ∈ UnitI :=
      ⟨by positivity, (div_le_one (hB.trans_le hp)).mpr (Nat.cast_le.mpr x.val_lt.le)⟩
    have hu := plateau_unit hB.le ht
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
    have hl : 1 - plateau B (x.val/p) ≤ 1 := sub_le_self _ hu.1
    dsimp [a,b]
    split_ifs with h k l
    · linarith
    · simpa using hl
    · simpa using hl
    rw [plateau_interior hB (le_of_not_gt h) (le_of_not_gt l)]
    simp
  refine (expect_le_expect (s := univ) (fun x _ => he x)).trans ?_
  rw [expect_add_distrib]
  linarith [show (4:ℝ)/B = 2/B+2/B by ring]

#print axioms plateau_cut
#print axioms plateau_mean
end Cyclic.Sharp.Obstruction
