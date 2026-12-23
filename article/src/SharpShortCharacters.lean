import SharpShortStability

/-! The grid embedding matches the sign of the finite Fourier transform.
A nontrivial fixed integral frequency is detected on every sufficiently
fine grid, with no primality condition. -/

noncomputable section
namespace Cyclic.Sharp
open MeasureTheory Finset UnitAddTorus
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {d k : ℕ}

theorem torus_char_add (m : Z d) (x y : Torus d) :
    mFourier m (x+y) = mFourier m x * mFourier m y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,smul_add,
    AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]

theorem torus_char_zero (m : Z d) : mFourier m (0 : Torus d) = 1 := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.zero_apply,fourier_eval_zero,prod_const_one]

theorem torus_char_sum (m : Z d) (u : Fin k → Torus d) (s : Finset (Fin k)) :
    mFourier m (∑ i ∈ s, u i) = ∏ i ∈ s, mFourier m (u i) := by
  induction s using Finset.induction_on with
  | empty => simp [torus_char_zero]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,torus_char_add,ih]

def embed (p d : ℕ) [NeZero p] : Grid p d →+ Torus d :=
  AddMonoidHom.mk' (fun x i => ZMod.toAddCircle (x i))
    (fun x y => funext fun i => map_add ZMod.toAddCircle (x i) (y i))

lemma embed_character {p : ℕ} [NeZero p] (m : Z d) (x : Grid p d) :
    mFourier m (embed p d x) = phase m x := by
  unfold phase char
  rw [mFourier,ContinuousMap.coe_mk]
  apply prod_congr rfl
  intro i _
  change fourier (m i) (ZMod.toAddCircle (x i)) = ZMod.stdAddChar ((m i : ZMod p) * x i)
  rw [fourier_apply,← map_zsmul,zsmul_eq_mul]
  rfl

lemma embed_trig {p : ℕ} [NeZero p] (S : Finset (Z d)) (c : Poly d) (x : Grid p d) :
    trig S c (embed p d x) = synth p S c x := by
  simp only [trig,synth,embed_character]

theorem detect {m : Z d} (h : m ≠ 0) :
    ∃ N : ℕ, ∀ (p : ℕ) [NeZero p], N ≤ p →
      ∃ y : Grid p d, mFourier m (embed p d y) ≠ 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨(m i).natAbs + 1,?_⟩
  intro p _ hp
  refine ⟨Pi.single i 1,?_⟩
  rw [embed_character,phase,char,prod_eq_single i]
  · rw [Pi.single_eq_same,Gowers.chi,mul_one]
    intro he
    have hz : (m i : ZMod p) = 0 := ZMod.injective_stdAddChar
      (he.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    exact hi (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
      (by rw [Int.abs_eq_natAbs]; exact Nat.cast_lt.mpr hp))
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji,Gowers.chi_zero]
  · simp

theorem haar_char_zero {X : Type} [MeasurableSpace X] [AddGroup X] [MeasurableAdd X]
    (μ : Measure X) [μ.IsAddLeftInvariant] (f : X → ℂ)
    (hf : ∀ x y, f (x+y) = f x * f y) {x : X} (hx : f x ≠ 1) :
    ∫ y, f y ∂μ = 0 := by
  have h := integral_add_left_eq_self (μ := μ) f x
  simp_rw [hf] at h
  rw [integral_const_mul] at h
  exact (mul_eq_zero.mp (show (f x - 1) * (∫ y, f y ∂μ) = 0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hx)

theorem torus_integral_char (m : Z d) :
    (∫ x, mFourier m x ∂haar d) = if m = 0 then 1 else 0 := by
  split
  next hm => simp [hm,mFourier_zero]
  next hm =>
    obtain ⟨N,hN⟩ := detect hm
    obtain ⟨x,hx⟩ := hN (N+1) (Nat.le_succ _)
    exact haar_char_zero _ _ (torus_char_add m) hx

theorem trig_continuous (S : Finset (Z d)) (c : Poly d) : Continuous (trig S c) :=
  continuous_finsetSum S fun i _ => continuous_const.mul (mFourier i).continuous

theorem trig_coeff (S : Finset (Z d)) (c : Poly d) {m : Z d} (hm : m ∈ S) :
    mFourierCoeff (trig S c) m = c m := by
  rw [coeff_integral]
  have he (x : Torus d) : mFourier (-m) x * trig S c x =
      ∑ j ∈ S, c j * mFourier (j-m) x := by
    rw [trig,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [sub_eq_add_neg,mFourier_add]
    ring
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,torus_integral_char,sub_eq_zero,mul_ite,mul_one,mul_zero]
    simp [hm]
  · intro i _
    exact (continuous_const.mul (mFourier (i-m)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

#print axioms embed_trig
#print axioms detect
#print axioms trig_coeff
end Cyclic.Sharp
end
