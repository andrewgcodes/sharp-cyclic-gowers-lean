import U3DenomQuarter

/-! Place the entire fractional part at the units position. The higher
digits lift the trivial character, and the affine readout absorbs the
shift by the original coordinate width. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.U3.Denom
open Cube (len)
open Predict (graph InBox)
set_option autoImplicit false

variable {n c d p r : ℕ} [NeZero p]


def raw (u v : ZMod p) (x : ZMod p) : ℝ :=
  (u.val:ℝ)/p + (v.val:ℝ)*x.val/p

theorem raw_fract (u v x : ZMod p) (m : ℕ) (h : (m:ZMod p) = u+v*x) :
    Int.fract (raw u v x) = (↑(m%p):ℝ)/p := by
  have he : ((u.val+v.val*x.val : ℕ) : ZMod p) = (m : ZMod p) := by
    rw [h,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have he' := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_natCast] at he'
  rw [raw,← add_div,← Nat.cast_mul,← Nat.cast_add,
    Int.fract_div_natCast_eq_div_natCast_mod,he']

theorem shifted_readout (u v x : ZMod p) {z : ℤ} {w : ℕ}
    (hz : z.natAbs ≤ p*w) (h : (z:ZMod p) = u+v*x) :
    Int.fract (raw u v x) + (↑(shifted p w z / p):ℝ) = (z:ℝ)/p + w := by
  let m := shifted p w z
  have he : (m:ℤ) = z+(p:ℤ)*w := shifted_cast hz
  have hm : (m:ZMod p) = u+v*x := by
    have he' := congrArg (fun a : ℤ => (a : ZMod p)) he
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_self,
      zero_mul,add_zero,h] using he'
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h₁ : (m:ℝ) = (z:ℝ)+p*w := by exact_mod_cast he
  have h₂ : (↑(m%p):ℝ) + p*↑(m/p:ℕ) = (m:ℝ) := by exact_mod_cast Nat.mod_add_div m p
  rw [raw_fract u v x m hm]
  change _ + (↑(m/p:ℕ):ℝ) = _
  field_simp
  linarith only [h₁,h₂]

def low (n : ℕ) (W : Fin r → ℕ) (u : Fin r → ZMod p) (j : Fin (dim n W)) : ℝ :=
  let t := position n W j
  if t.2.val = 0 then ((u t.1).val:ℝ)/p else 0

def slope (n : ℕ) (W : Fin r → ℕ) (v : Fin r → ZMod p) (j : Fin (dim n W)) : ℤ :=
  let t := position n W j
  if t.2.val = 0 then ((v t.1).val:ℤ) else 0

def coeff (n : ℕ) (W : Fin r → ℕ) (α : Fin r → ℝ) (j : Fin (dim n W)) : ℝ :=
  let t := position n W j
  α t.1 * ((2^n:ℕ):ℝ)^t.2.val

omit [NeZero p] in
theorem affine_eq (n : ℕ) (W : Fin r → ℕ) (u v : Fin r → ZMod p)
    (x : ZMod p) (j : Fin (dim n W)) :
    affine (low n W u) (slope n W v) x j =
      if (position n W j).2.val = 0 then
        raw (u (position n W j).1) (v (position n W j).1) x else 0 := by
  by_cases h : (position n W j).2.val = 0 <;> simp [affine,low,slope,raw,h]

theorem read_one (hn : 2 ≤ n) (u v x : ZMod p) (α : ℝ) {z : ℤ} {w : ℕ}
    (hz : z.natAbs ≤ p*w) (h : (z:ZMod p) = u+v*x) :
    ∑ j : Fin (places n w), (α * ((2^n:ℕ):ℝ)^j.val) *
      (Int.fract (if j.val = 0 then raw u v x else 0) +
        (digit (2^n) j.val (shifted p w z / p) : ℝ)) =
      α * ((z:ℝ)/p+w) := by
  let m := shifted p w z / p
  let t := places n w
  let j₀ : Fin t := ⟨0,by unfold t places; omega⟩
  have h₁ : (∑ j : Fin t, α * ((2^n:ℕ):ℝ)^j.val *
      Int.fract (if j.val = 0 then raw u v x else 0)) = α * Int.fract (raw u v x) := by
    rw [Fintype.sum_eq_single j₀]
    · simp [j₀]
    · intro j hj
      have h' : j.val ≠ 0 := fun he => hj (Fin.ext he)
      simp [h']
  have h₂ : ∑ j : Fin t, ((2^n:ℕ):ℝ)^j.val * (digit (2^n) j.val m:ℝ) = (m:ℝ) := by
    have he := congrArg (fun a : ℤ => (a:ℝ)) (digits_sum (shifted_lt (NeZero.pos p) hn hz))
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast] using he
  conv_lhs => simp only [mul_add,sum_add_distrib]
  rw [h₁,← shifted_readout u v x hz h,mul_add]
  rw [← h₂]
  simp only [mul_sum,mul_assoc]
  rfl

#print axioms shifted_readout
#print axioms read_one

theorem read_all (hn : 2 ≤ n) (W : Fin r → ℕ) (u v : Fin r → ZMod p)
    (α : Fin r → ℝ) (z : Fin r → ℤ) (x : ZMod p) (hz : ∀ i, (z i).natAbs ≤ p*W i)
    (h : ∀ i, (z i:ZMod p) = u i+v i*x) :
    ∑ j, coeff n W α j *
      (Int.fract (affine (low n W u) (slope n W v) x j) + (digits n p W z j:ℝ)) =
    ∑ i, α i * ((z i:ℝ)/p+W i) := by
  let F := fun t : Pos n W => (α t.1 * ((2^n:ℕ):ℝ)^t.2.val) *
    (Int.fract (if t.2.val = 0 then raw (u t.1) (v t.1) x else 0) +
      (digit (2^n) t.2.val (shifted p (W t.1) (z t.1)/p):ℝ))
  simp only [affine_eq]
  apply (sum_position n W F).trans
  apply sum_congr rfl
  intro i _
  dsimp only [F]
  exact read_one hn (u i) (v i) x (α i) (w := W i) (z := z i) (hz i) (h i)

theorem readout (hn : 2 ≤ n) (W : Fin r → ℕ) (u v : Fin r → ZMod p)
    (α : Fin r → ℝ) (z : Fin r → ℤ) (x : ZMod p) (hz : ∀ i, (z i).natAbs ≤ p*W i)
    (h : ∀ i, (z i:ZMod p) = u i+v i*x) (C : ℝ) :
    (C + ∑ i, α i * (z i:ℝ))/p = (C/p - ∑ i, α i * W i) +
      ∑ j, coeff n W α j *
        (Int.fract (affine (low n W u) (slope n W v) x j) + (digits n p W z j:ℝ)) := by
  rw [read_all hn W u v α z x hz h,add_div,sum_div]
  simp only [mul_add,sum_add_distrib,← mul_div_assoc]
  abel

omit [NeZero p] in
theorem affine_quarter (n : ℕ) (W : Fin r → ℕ) (u v : Fin r → ZMod p)
    (D : Finset (ZMod p)) :
    ∃ T ⊆ D, len D ≤ 4^r * len T ∧ ∃ lo : Fin (dim n W) → ℝ,
      ∀ x ∈ T, ∀ j, Int.fract (affine (low n W u) (slope n W v) x j) ∈
        Set.Ico (lo j) (lo j+1/4) := by
  obtain ⟨T,ht,hT,lo,hlo⟩ := quarter_box D (fun x i => raw (u i) (v i) x)
  refine ⟨T,ht,hT,fun j => if (position n W j).2.val = 0
    then lo (position n W j).1 else 0,?_⟩
  intro x hx j
  rw [affine_eq]
  by_cases hj : (position n W j).2.val = 0
  · simp only [hj,if_true]
    exact hlo x hx _
  · norm_num [hj]

#print axioms readout
#print axioms affine_quarter
end Cyclic.U3.Denom
end
