import ShortIndividualJoint

/-! §7.1. Uniform integral coordinates for a function with small additive
defect and a bounded alphabet. Both cardinality bounds depend only on K.
Padding to a common length preserves the bounds for a whole family. -/

noncomputable section

open Finset
open scoped Classical Pointwise

namespace Cyclic.Short
open Cube Counting
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {d m L n : ℕ} {K : ℝ}

namespace Individual

/-- Zero padding leaves the set of joint defects no larger. -/
theorem pad (hd : d ≤ m) (U : Fin d → V) (b : H → Fin d → ℤ)
    (hb : ∀ x j, (b x j).natAbs ≤ L) :
    ∃ (U' : Fin m → V) (b' : H → Fin m → ℤ),
      (∀ x j, (b' x j).natAbs ≤ L) ∧ len (defects b') ≤ len (defects b) ∧
      ∀ x, (∑ j, b x j • U j) = ∑ j, b' x j • U' j := by
  let e := Fin.castLEEmb hd
  let U' := Function.extend e U (fun _ => 0)
  let b' := fun x => Function.extend e (b x) (fun _ => 0)
  have be (x j) : b' x (e j) = b x j := e.injective.extend_apply _ _ _
  have bz (x j) (hj : j ∉ Set.range e) : b' x j = 0 := Function.extend_apply' _ _ _ hj
  refine ⟨U',b',?_,?_,?_⟩
  · intro x j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [be]
      exact hb x i
    · simp [bz x j hj]
  · apply defect_size_mono
    intro x y u v he
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      simp only [defect, Pi.sub_apply, Pi.add_apply, be]
      exact congrFun he i
    · simp [defect, fun x => bz x j hj]
  · intro x
    apply Fintype.sum_of_injective e e.injective
    · intro j hj
      rw [bz x j hj,zero_smul]
    · intro i
      rw [be,show U' (e i) = U i from e.injective.extend_apply _ _ _]

theorem coord_bound_aux (hm : 5 ≤ m) (hd : d ≤ m) :
    d * (bound d (6*4) * 4) ≤ 2^(m^6) := by
  have hb : 6*4 ≤ 2^m := le_trans (by decide : 6*4 ≤ 2^5) (Nat.pow_le_pow_right (by decide) hm)
  have hl : d ≤ 2^m := hd.trans Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul hl (Nat.mul_le_mul (bound_le (by omega : 2 ≤ m) hd hb) (le_refl 4))).trans ?_
  rw [show 4 = 2^2 by rfl, ← pow_add, ← pow_add, pow_succ m 5]
  apply Nat.pow_le_pow_right (by decide)
  have h5 : m ≤ m^5 := Nat.le_self_pow (by decide) _
  exact le_trans (by omega : m + (m^5 + 2) ≤ m^5 * 3) (Nat.mul_le_mul_left _ (by omega))

set_option exponentiation.threshold 1300001 in
theorem coord_bound (hn : 2 ≤ n) (hd : d ≤ n^208000) :
    d * (bound d (6*4) * 4) ≤ 2^(n^1300000) := by
  have np : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  have h5 : 5 ≤ n^208000 := by
    exact le_trans (by decide : 5 ≤ 2^3) ((Nat.pow_le_pow_left hn 3).trans
      (Nat.pow_le_pow_right np (by decide : 3 ≤ 208000)))
  refine (coord_bound_aux h5 hd).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) hn) (by decide))

theorem combined_defect (f t : H → V) (hk : 2 ≤ K) (hf : len (defects f) ≤ K)
    (ht : len (values t) ≤ K^288310) : len (defects (f-t)) ≤ K^864931 := by
  have hk0 : 0 ≤ K := by linarith
  refine (def_len_sub f t).trans ?_
  have h := (defect_size_of_values t).trans (pow_le_pow_left₀ (len_nonneg _) ht 3)
  refine (mul_le_mul hf h (len_nonneg _) hk0).trans_eq ?_
  rw [← pow_mul, mul_comm, ← pow_succ]

end Individual

open Individual

variable [Module ℚ V]

/-- The sharper, unpadded conclusion of §7.1. -/
theorem individual_unpadded (f : H → V) (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n)
    (hdef : len (defects f) ≤ K) (him : len (values f) ≤ 2^n) :
    ∃ d ≤ n^208000, ∃ (U : Fin d → V) (b : H → Fin d → ℤ) (t : H → V),
      (∀ x j, (b x j).natAbs ≤ 2^(n^1300000)) ∧ len (values t) ≤ K^288310 ∧
      len (defects b) ≤ K^864931 ∧ ∀ x, f x = (∑ j, b x j • U j) + t x := by
  obtain ⟨d,hd,U,z,t,hz,ht,he⟩ := initial f hn hk hkn hdef him
  have he' (x) : (f-t) x = ∑ j, z x j • U j := by
    rw [Pi.sub_apply,he,add_sub_cancel_right]
  obtain ⟨U',b,hb,hsize,heq⟩ := refine_coordinates (f-t) U z hz he'
  exact ⟨d,hd,U',b,t,fun x j => (hb x j).trans (coord_bound hn hd),ht,
    hsize.trans (combined_defect f t hk hdef ht),fun x => sub_eq_iff_eq_add.mp (heq x)⟩

/-- A uniform length chosen externally may be used for all functions.
Neither the tag nor the joint defect bound increases with the padding. -/
theorem individual_padded (f : H → V) (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n)
    (hdef : len (defects f) ≤ K) (him : len (values f) ≤ 2^n) (hd : n^208000 ≤ d) :
    ∃ (U : Fin d → V) (b : H → Fin d → ℤ) (t : H → V),
      (∀ x j, (b x j).natAbs ≤ 2^(n^1300000)) ∧ len (values t) ≤ K^1300000 ∧
      len (defects b) ≤ K^1300000 ∧ ∀ x, f x = (∑ j, b x j • U j) + t x := by
  obtain ⟨m,hm,U,b,t,hb,ht,hdef',he⟩ := individual_unpadded f hn hk hkn hdef him
  obtain ⟨U',b',hb',hs,he'⟩ := pad (hm.trans hd) U b hb
  have hk1 : 1 ≤ K := by linarith
  refine ⟨U',b',t,hb',ht.trans (pow_le_pow_right₀ hk1 (by decide)),
    hs.trans (hdef'.trans (pow_le_pow_right₀ hk1 (by decide))),?_⟩
  intro x
  rw [he,he']

set_option exponentiation.threshold 1300001 in
/-- §7.1, with a single absolute exponent for all four bounds. -/
theorem individual (f : H → V) (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n)
    (hdef : len (defects f) ≤ K) (him : len (values f) ≤ 2^n) :
    ∃ (U : Fin (n^1300000) → V) (b : H → Fin (n^1300000) → ℤ) (t : H → V),
      (∀ x j, (b x j).natAbs ≤ 2^(n^1300000)) ∧ len (values t) ≤ K^1300000 ∧
      len (defects b) ≤ K^1300000 ∧ ∀ x, f x = (∑ j, b x j • U j) + t x :=
  individual_padded f hn hk hkn hdef him
    (Nat.pow_le_pow_right (n := n) (lt_of_lt_of_le (by decide : 0 < 2) hn) (by decide : 208000 ≤ 1300000))

#print axioms Individual.pad
#print axioms individual_unpadded
#print axioms individual_padded
#print axioms individual

end Cyclic.Short
end
