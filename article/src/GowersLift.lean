import GowersCollisions

/-!
Lift representatives independently by −1, 0 or 1. On any nondegenerate
successful cube, at least one assignment of the eight shifts makes the
real third difference exactly zero. The averaging is entirely finite.
-/
noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

open Counting
open scoped Classical

variable {p : ℕ} [NeZero p]

def offset (a : ZMod 3) : ℤ := (a.val : ℤ) - 1

theorem offset_bounds (a : ZMod 3) : -1 ≤ offset a ∧ offset a ≤ 1 := by
  have h := a.val_lt
  unfold offset
  omega

theorem three_offsets (k : ℤ) (hk : -4 < k ∧ k < 4) :
    ∃ a b c : ZMod 3, offset a + offset b + offset c = k := by
  let a : Fin 3 := ⟨min 2 (k+3).toNat, by omega⟩
  let b : Fin 3 := ⟨min 2 (k+1).toNat, by omega⟩
  let c : Fin 3 := ⟨min 2 (k-1).toNat, by omega⟩
  refine ⟨a,b,c,?_⟩
  change (a.val : ℤ) - 1 + ((b.val : ℤ) - 1) + ((c.val : ℤ) - 1) = k
  simp only [a,b,c]
  omega

theorem offset_assignment (k : ℤ) (hk : -4 < k ∧ k < 4) :
    ∃ v : Cube.Idx → ZMod 3, Cube.alt (fun i => offset (v i)) = k := by
  obtain ⟨a,b,c,he⟩ := three_offsets k hk
  let v : Cube.Idx → ZMod 3 := fun
    | (false,false,false) => a
    | (false,true,true) => b
    | (true,false,true) => c
    | _ => 1
  refine ⟨v,?_⟩
  have h1 : offset 1 = 0 := by decide
  simp only [Cube.alt, v, h1]
  omega

def representatives (ξ : H → ZMod p) (x : H) : ℤ := (ξ x).val

def liftFreq (ξ : H → ZMod p) (r : H → ZMod 3) (x : H) : ℝ :=
  (↑(ξ x).val : ℝ) / p + offset (r x)

omit [Fintype H] in
theorem carry {ξ : H → ZMod p} {q : Cube.Box H} (hz : Cube.delta ξ q = 0) :
    ∃ k : ℤ, (-4 < k ∧ k < 4) ∧ Cube.delta (representatives ξ) q = (p:ℤ)*k := by
  have h0 : (↑(Cube.delta (representatives ξ) q) : ZMod p) = 0 := by
    simpa only [Cube.delta, Cube.alt, representatives, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val] using (show Cube.delta ξ q = 0 from hz)
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hb (i : Cube.Idx) : 0 ≤ representatives ξ (Cube.vertex i q) ∧
      representatives ξ (Cube.vertex i q) < p := by
    unfold representatives
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩
  have h1 := hb (false,false,false)
  have h2 := hb (false,false,true)
  have h3 := hb (false,true,false)
  have h4 := hb (false,true,true)
  have h5 := hb (true,false,false)
  have h6 := hb (true,false,true)
  have h7 := hb (true,true,false)
  have h8 := hb (true,true,true)
  refine ⟨k,?_,hk⟩
  have hp : (0:ℤ) ≤ p := Int.natCast_nonneg _
  simp only [Cube.delta, Cube.alt] at hk
  constructor
  · apply Int.lt_of_mul_lt_mul_left _ hp
    rw [← hk]
    omega
  · apply Int.lt_of_mul_lt_mul_left _ hp
    rw [← hk]
    omega

omit [Fintype H] [NeZero p] in
theorem lift_delta (ξ : H → ZMod p) (r : H → ZMod 3) (q : Cube.Box H) :
    Cube.delta (liftFreq ξ r) q =
    ↑(Cube.delta (representatives ξ) q) / (p:ℝ) +
      ↑(Cube.alt (fun i => offset (r (Cube.vertex i q)))) := by
  simp only [Cube.delta, Cube.alt, liftFreq, representatives, Int.cast_sub, Int.cast_natCast,
    sub_div]
  abel

omit [Fintype H] in
theorem valid_assignment {A : H → Prop} {ξ : H → ZMod p} {q : Cube.Box H}
    (hq : Cube.valid A ξ q) :
    ∃ v : Cube.Idx → ZMod 3, ∀ r : H → ZMod 3, (fun i => r (Cube.vertex i q)) = v →
      Cube.valid A (liftFreq ξ r) q := by
  have hz : Cube.delta ξ q = 0 := (Cube.delta_zero _ _ _ _ _).mpr hq.2
  obtain ⟨k,hk,he⟩ := carry hz
  obtain ⟨v,hv⟩ := offset_assignment (-k) (by omega)
  refine ⟨v,fun r hr => ⟨hq.1,(Cube.delta_zero _ _ _ _ _).mp ?_⟩⟩
  subst v
  have hl : Cube.alt (fun i => offset (r (Cube.vertex i q))) = -k := hv
  rw [lift_delta, he, hl, Int.cast_mul, Int.cast_natCast, Int.cast_neg]
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  field_simp
  ring

theorem lift_success {A : H → Prop} {ξ : H → ZMod p} {q : Cube.Box H}
    (hq : Cube.valid A ξ q) (hd : Distinct q) :
    1/(3:ℝ)^8 ≤ Cube.pr (fun r : H → ZMod 3 => Cube.valid A (liftFreq ξ r) q) := by
  obtain ⟨v,hv⟩ := valid_assignment hq
  rw [← label_probability hd v]
  exact Cube.pr_mono hv

theorem exists_lift (A : H → Prop) (ξ : H → ZMod p) :
    ∃ r : H → ZMod 3,
      (Cube.pr (Cube.valid A ξ) - 28 / size H) / 3^8 ≤ Cube.pr (Cube.valid A (liftFreq ξ r)) := by
  let S := fun q => Cube.valid A ξ q ∧ Distinct q
  let P := fun (q : Cube.Box H) (r : H → ZMod 3) => Cube.valid A (liftFreq ξ r) q
  have hd : Cube.pr (Cube.valid A ξ) - 28 / size H ≤ Cube.pr S :=
    Cube.pr_replace le_rfl collisions
  have hm := Cube.pr_partial S P (b := 1 / (3:ℝ)^8) fun _ h => lift_success h.1 h.2
  have he : (Cube.pr (Cube.valid A ξ) - 28 / size H) / 3^8 ≤
      𝔼 r, Cube.pr (Cube.valid A (liftFreq ξ r)) := by
    rw [div_eq_mul_one_div]
    apply le_trans (mul_le_mul_of_nonneg_right hd (by positivity))
    apply hm.trans
    rw [pr_expect, ← univ_product_univ, expect_product, expect_comm]
    simp only [pr_expect, P, le_refl]
  obtain ⟨r,_,hr⟩ := exists_le_of_le_expect univ_nonempty he
  exact ⟨r,hr⟩

#print axioms carry
#print axioms valid_assignment
#print axioms exists_lift
end Cyclic.Gowers
