import OrdersChartReach

/-! Split the lattice before choosing any rowwise models.
Coarse and fine entries are exact linear readouts of the
original lift. Only the coarse entries have uniform height. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
variable {Z : ZMod p → Vec r}

structure Digits [NeZero p] (n K C : ℕ) (Z : ZMod p → Vec r) (b : Fin r → Vec r)
    (D : Vec r →ₗ[ℝ] Vec r) where
  finePart : ZMod p → Coeff r
  coarse : ZMod p → Coeff r
  large : ∀ x i, |coarse x i| ≤ ((C^9:ℕ):ℤ)
  small : ∀ x, Within (extent K C b) (finePart x)
  regular : Regular n coarse
  readout : ∀ x i, (finePart x i:ℝ) = ShortGrid.mask b C D (Z x) i
  long : ∀ x i, (coarse x i:ℝ) = (D-ShortGrid.mask b C D) (Z x) i
  eq : ∀ x, Z x = combine b (coarse x) + combine (fun i => col C (b i)) (finePart x)

lemma scalar_bound {x : ℝ} {z : ℤ} (hK : 2 ≤ K) (hC : K^7 ≤ C) (hn : 2^n ≤ K)
    (hx : 0 < x) (hz : |(z:ℝ)| * x ≤ ((2:ℝ)^n)^4) (hs : x ≤ radius C) :
    z.natAbs ≤ (K^2)^10 * side K C x := by
  have h₁ : K ≤ K^2 := Nat.le_self_pow (by decide) _
  have h₂ : ((2:ℝ)^n)^4 ≤ ((K^2:ℕ):ℝ)^4 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn.trans h₁) _
  have he := ShortGrid.short_bound (hK.trans h₁) hx (fine' hK hC hx hs) (hz.trans h₂)
  rw [side,if_pos hs]
  rw [Int.abs_eq_natAbs] at he
  exact_mod_cast he

theorem digits [NeZero p] (hK : 2 ≤ K) (hC : K^7 ≤ C) (hn : 2^n ≤ K)
    (hZ : Lifts n Z) {D : Vec r →ₗ[ℝ] Vec r}
    (hd : ∀ x i, ∃ m : ℤ, D (Z x) i = m)
    (he : ∀ x, x = ∑ i, D x i • b i) (hp : ∀ i, 0 < ‖b i‖)
    (hb : ∀ i x, |D x i| * ‖b i‖ ≤ (2:ℝ)^(3*r) * ‖x‖) :
    Nonempty (Digits n K C Z b D) := by
  choose m hm using hd
  let δ := fun x i => if ‖b i‖ ≤ radius C then m x i else 0
  let T := fun x i => if ‖b i‖ ≤ radius C then 0 else m x i
  have hu (x : ZMod p) (i : Fin r) : |(m x i:ℝ)| * ‖b i‖ ≤ ((2:ℝ)^n)^4 := by
    rw [← hm]
    exact ShortGrid.dual_bound hZ hb i x
  have ht (x i) : (T x i:ℝ) = (D-ShortGrid.mask b C D) (Z x) i := by
    by_cases h : ‖b i‖ ≤ radius C <;> simp [T,ShortGrid.mask_apply,h,hm]
  refine ⟨⟨δ,T,?_,?_,ShortGrid.regular_digits hZ.regular _ ht,?_,ht,?_⟩⟩
  · intro x i
    unfold T
    split
    · simp
    · rename_i h
      have h₁ := (Nat.le_self_pow (show 7 ≠ 0 by decide) K).trans hC
      apply ShortGrid.long_bound (hK.trans h₁) (lt_of_not_ge h)
      exact (hu x i).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn.trans h₁) _)
  · intro x i
    unfold δ extent
    split
    · rename_i h
      exact scalar_bound hK hC hn (hp i) (hu x i) h
    simp
  · intro x i
    by_cases h : ‖b i‖ ≤ radius C <;> simp [δ,ShortGrid.mask_apply,h,hm]
  intro x
  conv_lhs => rw [he (Z x)]
  rw [ShortGrid.combine_apply,ShortGrid.combine_apply,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hm]
  by_cases h : ‖b i‖ ≤ radius C <;>
    simp only [T,δ,col,h,↓reduceIte,zero_smul,zero_add,add_zero,Int.cast_smul_eq_zsmul]

#print axioms digits
end Cyclic.Orders.Joint.Chart
end
