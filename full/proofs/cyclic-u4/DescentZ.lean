import DescentLinear

/-! Heisenberg realization of a translated bracket term. Its first
horizontal pair uses the two translated characters. The remaining s-slots
keep the untranslated base coordinates, so their corrections cancel the
carries of the first s-coordinate exactly. -/
noncomputable section
namespace Cyclic.Descent.ZBlock
open Coord Finset Partners.Strip Denom.Return
set_option autoImplicit false

variable {p j m a : ℕ} {X Y : H p j → ℚ}

def raw (X Y : H p j → ℚ) (v : J p j) (n : Fin j → ℤ) : Block (Slot j) :=
  ⟨(Option.elim · (linear X v n) (fracCoord p n)),
    (Option.elim · (linear Y v n) (fun i => -freq X i * linear Y v n)), 0⟩

def chosen (X Y : H p j → ℚ) (v : J p j) (y : H p j) : Block (Slot j) :=
  ⟨(Option.elim · (value X v y) (fracCoord p (canon y))),
    (Option.elim · (value Y v y) (fun i => Int.fract (-freq X i * value Y v y))),
    Z X Y (rep y + v)⟩

lemma coherent (X Y : H p j → ℚ) (v : J p j) (x : H p j) (h : Fin a → H p j) :
    Block.Coherent (fun u => raw X Y v (along x h u)) := by
  refine ⟨?_,?_,Poly.const 0⟩
  · rintro (_|i)
    · exact linear_poly X v x h
    · exact frac_poly x h i
  · rintro (_|i)
    · exact linear_poly Y v x h
    · exact (linear_poly Y v x h).scale (-freq X i)

variable [NeZero p]

lemma bounded (hX : Char m X) (hY : Char m Y) (v : J p j) (y : H p j) :
    Block.Bounded m (chosen X Y v y) := by
  refine ⟨?_,?_,fract_bound _⟩
  · rintro (_|i)
    · exact hX.2.1 _
    · exact frac_bound y i
  · rintro (_|i)
    · exact hY.2.1 _
    · exact fract_bound _

variable {y : H p j} {n k : Fin j → ℤ}

lemma cancel_carries (X Y : H p j → ℚ) (v : J p j) (hc : Carries y n k) :
    (∑ i, (raw X Y v n).t i * ((chosen X Y v y).s i - (raw X Y v n).s i)) =
    linear Y v n * (value X v y - linear X v (canon y)) := by
  rw [Fintype.sum_option]
  simp only [raw,chosen,Option.elim,hc.frac]
  have he : (∑ i, -freq X i * linear Y v n * (k i : ℚ)) =
      -linear Y v n * (linear X v (canon y) - linear X v n) := by
    rw [linear_diff hc,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  ring

lemma compatible (hc : Carries y n k) (hX : Char m X) (hY : Char m Y) (v : J p j) :
    Block.Compatible (raw X Y v n) (chosen X Y v y) := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|i)
    · exact linear_whole hc hX v
    · exact hc.frac_whole i
  · rintro (_|i)
    · exact linear_whole hc hY v
    · change Whole (Int.fract (-freq X i * value Y v y) - -freq X i * linear Y v n)
      convert (Whole.fract (-freq X i * value Y v y)).add
        ((freq_whole hX i).neg.mul (linear_whole hc hY v)) using 1
      ring
  · rw [cancel_carries X Y v hc]
    change Whole (Z X Y (rep y + v) - 0 - _)
    rw [sub_zero]
    exact central_whole hc hX hY v

theorem polynomial (hX : Char m X) (hY : Char m Y) (v : J p j) :
    Block.Polynomial (chosen X Y v) := by
  intro a x h
  refine ⟨_,coherent X Y v x h,?_⟩
  intro u
  obtain ⟨k,hk⟩ := carries x h u
  exact compatible hk hX hY v

theorem provides (hX : Char m X) (hY : Char m Y) (w : H p j) (s : J p j) :
    Block.Provides (Slot j) m (fun y => Z X Y (slice w y + s)) := by
  let v := p • rep w + s
  refine ⟨chosen X Y v,polynomial hX hY v,bounded hX hY v,?_⟩
  intro y
  simp only [chosen,v,slice,add_assoc]

#print axioms cancel_carries
#print axioms provides

end Cyclic.Descent.ZBlock
