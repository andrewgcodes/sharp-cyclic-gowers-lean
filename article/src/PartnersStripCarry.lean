import PartnersStripIdentity

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] {p j m : ℕ} {X Y : H p j → ℚ}


lemma abs_plane {f : G → ℚ} {B : ℚ} (hf : ∀ x, |f x| ≤ B) (x b c : G) :
    |plane f x b c| ≤ 4*B := by
  have h (u v) := (abs_sub _ _).trans (add_le_add (hf u) (hf v))
  exact (abs_sub _ _).trans ((add_le_add (h x (x+b)) (h (x+c) (x+b+c))).trans_eq (by ring))

lemma Z_abs (X Y : H p j → ℚ) (z : J p j) : |Z X Y z| ≤ 1 := by
  unfold Z
  rw [abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

lemma delta_Z_abs (X Y : H p j → ℚ) (x a b c : J p j) :
    |delta (Z X Y) (x,a,b,c)| ≤ 8 := by
  rw [delta_planes]
  apply (abs_sub _ _).trans
  exact (add_le_add (abs_plane (Z_abs X Y) _ _ _) (abs_plane (Z_abs X Y) _ _ _)).trans_eq
    (by norm_num)

lemma mult_abs (hX : Char m X) (a : J p j) {l : ℚ} (hl : |l| ≤ (2:ℚ)^m) (u : J p j) :
    |mult X a l u| ≤ 3*(2:ℚ)^m := by
  apply (abs_sub _ _).trans
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hl (hX.2.1 _)))
    (hX.2.1 _)).trans_eq (by ring)

lemma bounded_integer {x : ℚ} {b : ℕ} (h : Whole x) (hb : |x| ≤ (2:ℚ)^b) :
    ∃ z : ℤ, z.natAbs ≤ 2^b ∧ x = (z:ℚ) := by
  obtain ⟨z,rfl⟩ := h
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hb
  exact ⟨z,by exact_mod_cast hb,rfl⟩

variable [NeZero p]

/-- The principal term may use any integral primitive with the same
horizontal variation. Both remaining integer coefficients are bounded. -/
theorem carry_general (hX : Char m X) (hY : Char m Y) (x a b c : J p j)
    {l : ℚ} (hl : Whole (l + X (ρ p j a))) (hl' : |l| ≤ (2:ℚ)^m) :
    ∃ r s : ℤ, r.natAbs ≤ 2^(m+m+6) ∧ s.natAbs ≤ 2^(m+m+6) ∧
      delta (Z X Y) (x,a,b,c) = -plane (fun u => mult X a l u * Y (ρ p j u)) x b c +
        (r:ℚ) + (s:ℚ) * Y (ρ p j a) := by
  let B := (2:ℚ)^m
  have hb : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hb' : (2:ℚ)^(m+m+6) = B*B*64 := by rw [pow_add,pow_add]; norm_num [B]
  have h₁ := (hX.pull (ρ p j)).plane_int (x+a) b c
  have h₂ := abs_plane (hX.pull (ρ p j)).2.1 (x+a) b c
  obtain ⟨s,hs,hes⟩ := bounded_integer h₁.neg (b := m+m+6)
    (by rw [abs_neg,hb']; exact h₂.trans (show 4*B ≤ B*B*64 by nlinarith))
  have h₃ (u : J p j) : |mult X a l u * Y (ρ p j u)| ≤ 3*B*B := by
    rw [abs_mul]
    exact mul_le_mul (mult_abs hX a hl' u) (hY.2.1 _) (abs_nonneg _) (by positivity)
  have h₄ := abs_plane h₃ x b c
  have h₅ := mul_le_mul h₂ (hY.2.1 (ρ p j a)) (abs_nonneg _) (by positivity)
  obtain ⟨r,hr,her⟩ := bounded_integer (carry_int hX hY x a b c l hl) (b := m+m+6) (by
    rw [hb']
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    refine (add_le_add ((abs_add_le _ _).trans
      (add_le_add (delta_Z_abs _ _ _ _ _ _) h₄)) h₅).trans ?_
    change 8+4*(3*B*B)+4*B*B ≤ B*B*64
    nlinarith)
  refine ⟨r,s,hr,hs,?_⟩
  rw [← her,← hes]
  ring

/-- The formula on an arbitrary cube, independent of derivative agreement. -/
theorem carry (hX : Char m X) (hY : Char m Y) (x a b c : J p j) :
    ∃ r s : ℤ, r.natAbs ≤ 2^(m+m+6) ∧ s.natAbs ≤ 2^(m+m+6) ∧
      delta (Z X Y) (x,a,b,c) =
        -plane (fun u => (-defect X (ρ p j u) (ρ p j a)) * Y (ρ p j u)) x b c +
          (r:ℚ) + (s:ℚ) * Y (ρ p j a) := by
  have he (u) : mult X a (-X (ρ p j a)) u = -defect X (ρ p j u) (ρ p j a) := by
    rw [mult,defect,map_add]
    abel
  simpa only [he] using carry_general hX hY x a b c (l := -X (ρ p j a))
    (by rw [neg_add_cancel]; exact Whole.zero) (by rw [abs_neg]; exact hX.2.1 _)

#print axioms carry_general
#print axioms carry

end Cyclic.Partners.Strip
end
