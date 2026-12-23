import DescentSection

/-! Linear representatives evaluated at the translated argument. The
integer carries enter the linear part, while the within-cover change of
representative can be multiplied by a character without losing integrality. -/
noncomputable section
namespace Cyclic.Descent.ZBlock
open Coord Finset Partners.Strip Denom.Return
set_option autoImplicit false

variable {p j m a : ℕ} {X Y : H p j → ℚ}

def coeff (X : H p j → ℚ) (i : Fin j) := X (Pi.single i 1)

def freq (X : H p j → ℚ) (i : Fin j) := (p:ℚ) * coeff X i

def linear (X : H p j → ℚ) (v : J p j) (n : Fin j → ℤ) :=
  X₀ X v + ∑ i, coeff X i * (n i : ℚ)

def value (X : H p j → ℚ) (v : J p j) (y : H p j) := X (ρ p j (rep y + v))

lemma linear_poly (X : H p j → ℚ) (v : J p j) (x : H p j) (h : Fin a → H p j) :
    Poly 1 (fun u => linear X v (along x h u)) :=
  (Poly.const _).add (Poly.sum (fun i u => coeff X i * (along x h u i : ℚ))
    (fun i => (along_poly x h i).scale _))

lemma freq_whole (hX : Char m X) (i : Fin j) : Whole (freq X i) := hX.times _

lemma linear_diff {y : H p j} {n k : Fin j → ℤ} (hc : Carries y n k)
    (X : H p j → ℚ) (v : J p j) :
    linear X v (canon y) - linear X v n = ∑ i, freq X i * (k i : ℚ) := by
  rw [linear,linear,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub,hc.rat,freq]
  ring

variable [NeZero p]

lemma linear_canon (X : H p j → ℚ) (v : J p j) (y : H p j) :
    linear X v (canon y) = X₀ X (rep y) + X₀ X v := by
  rw [linear,add_comm]
  congr 1
  unfold X₀
  apply sum_congr rfl
  intro i _
  have hlt : (y i).val < p^2 := (y i).val_lt.trans_le (by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right p (NeZero.pos p))
  rw [rep,ZMod.val_natCast_of_lt hlt,nsmul_eq_mul,canon,Int.cast_natCast,coeff,mul_comm]

lemma base_gap (hX : Char m X) (v : J p j) (y : H p j) {b : ℚ} (hb : Whole ((p:ℚ)*b)) :
    Whole ((linear X v (canon y) - X₀ X (rep y + v)) * b) := by
  rw [linear_canon]
  exact hX.multiple _ _ hb

lemma base_whole (hX : Char m X) (v : J p j) (y : H p j) :
    Whole (value X v y - linear X v (canon y)) := by
  have e := base_gap hX v y (b := 1) ⟨p,by simp⟩
  rw [mul_one] at e
  convert (hX.represent (rep y + v)).sub e using 1
  unfold value
  abel

lemma linear_whole {y : H p j} {n k : Fin j → ℤ} (hc : Carries y n k)
    (hX : Char m X) (v : J p j) :
    Whole (value X v y - linear X v n) := by
  have he : Whole (linear X v (canon y) - linear X v n) := by
    rw [linear_diff hc]
    exact Whole.sum _ (fun i => (freq_whole hX i).mul ⟨k i,rfl⟩)
  convert (base_whole hX v y).add he using 1
  abel

lemma central_whole {y : H p j} {n k : Fin j → ℤ} (hc : Carries y n k)
    (hX : Char m X) (hY : Char m Y) (v : J p j) :
    Whole (Z X Y (rep y + v) - linear Y v n * (value X v y - linear X v (canon y))) := by
  have e₁ := Whole.fract (value Y v y * (value X v y - X₀ X (rep y + v)))
  have e₂ := base_gap hX v y (hY.times (ρ p j (rep y + v)))
  have e₃ := (linear_whole hc hY v).mul (base_whole hX v y)
  convert (e₁.add e₂).add e₃ using 1
  unfold Z value
  ring

#print axioms central_whole

end Cyclic.Descent.ZBlock
