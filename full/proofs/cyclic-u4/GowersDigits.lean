import GowersGrid

/-!
An exact finite digit decomposition. On the half interval, the sum of two
representatives never wraps, so affine relations lift to ordinary integers.
The same fact on the low digit makes the high digit affine too.
-/

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate
namespace Cyclic.Gowers
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {d : ℕ}

open scoped Classical

variable {N p L : ℕ} [NeZero N] [NeZero p]

def Half (x : ZMod N) : Prop := 2 * x.val < N

def Window (N L : ℕ) (x : ZMod p) : Prop :=
  x.val < N * L ∧ Half (x.val : ZMod N)

def repeatBlocks (p L : ℕ) (f : ZMod N → ℂ) (x : ZMod p) : ℂ :=
  if x.val < N * L then f (x.val : ZMod N) else 0

omit [NeZero N] in
theorem half_affine (z : Corners d (ZMod N)) (ha : Affine z) (hh : ∀ w, Half (z w)) :
    Affine (fun w => (z w).val) := by
  have he (u v : Finset (Fin d)) : (z u).val + (z v).val < N := by
    have hu := hh u
    have hv := hh v
    unfold Half at *
    omega
  intro w i hi
  have h := congrArg ZMod.val (ha w i hi)
  rw [ZMod.val_add_of_lt (he _ _), ZMod.val_add_of_lt (he _ _)] at h
  exact h

omit [NeZero N] [NeZero p] in
theorem window_affine (hp : 2 * (N*L) ≤ p) (z : Grid d (Window (p := p) N L)) :
    Affine (fun w => (z.val w).val) :=
  half_affine _ z.property.1 fun w => by
    have hv := (z.property.2 w).1
    unfold Half
    omega

omit [NeZero N] [NeZero p] in
def low (z : Grid d (Window (p := p) N L)) (w : Finset (Fin d)) : ZMod N :=
  (z.val w).val

omit [NeZero N] [NeZero p] in
theorem low_affine (hp : 2 * (N*L) ≤ p) (z : Grid d (Window (p := p) N L)) :
    Affine (low z) := by
  intro w i hi
  unfold low
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact congrArg Nat.cast (window_affine hp z w i hi)

def high (z : Grid d (Window (p := p) N L)) (w : Finset (Fin d)) : Fin L :=
  ⟨(z.val w).val / N, (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr
    (by rw [Nat.mul_comm]; exact (z.property.2 w).1)⟩

omit [NeZero p] in
theorem recombine (z : Grid d (Window (p := p) N L)) (w : Finset (Fin d)) :
    (low z w).val + N * (high z w).val = (z.val w).val := by
  unfold low high
  rw [ZMod.val_natCast]
  exact Nat.mod_add_div _ _

omit [NeZero p] in
theorem high_affine (hp : 2 * (N*L) ≤ p) (z : Grid d (Window (p := p) N L)) :
    Affine (fun w => (high z w).val) := by
  have hl := half_affine _ (low_affine hp z) (fun w => (z.property.2 w).2)
  intro w i hi
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos N)
  rw [Nat.mul_add, Nat.mul_add]
  have h1 := hl w i hi
  have h2 := window_affine hp z w i hi
  have h3 := recombine z (insert i w)
  have h4 := recombine z ∅
  have h5 := recombine z w
  have h6 := recombine z {i}
  dsimp only at h1 h2 ⊢
  omega

omit [NeZero p] in
def splitDigits (hp : 2 * (N*L) ≤ p) (z : Grid d (Window (p := p) N L)) :
    Grid d (Half (N := N)) × Block d L :=
  (⟨low z, low_affine hp z, fun w => (z.property.2 w).2⟩, ⟨high z, high_affine hp z⟩)

def digitSum (a : Grid d (Half (N := N))) (b : Block d L) (w : Finset (Fin d)) : ℕ :=
  (a.val w).val + N * (b.val w).val

theorem digitSum_lt (a : Grid d (Half (N := N))) (b : Block d L) (w : Finset (Fin d)) :
    digitSum a b w < N*L := by
  have hn := (a.val w).val_lt
  have hb := Nat.mul_le_mul_left N (b.val w).isLt
  rw [Nat.mul_succ] at hb
  unfold digitSum
  omega

omit [NeZero N] in
theorem digitSum_affine (a : Grid d (Half (N := N))) (b : Block d L) :
    Affine (digitSum a b) := by
  intro w i hi
  have h1 := half_affine a.val a.property.1 a.property.2 w i hi
  have h2 := congrArg (N * ·) (b.property w i hi)
  dsimp only at h1 h2
  rw [Nat.mul_add, Nat.mul_add] at h2
  unfold digitSum
  omega

def joinDigits (hp : 2 * (N*L) ≤ p) (a : Grid d (Half (N := N))) (b : Block d L) :
    Grid d (Window (p := p) N L) := by
  refine ⟨fun w => ↑(digitSum a b w), ?_, ?_⟩
  · intro w i hi
    dsimp only
    rw [← Nat.cast_add, ← Nat.cast_add, digitSum_affine a b w i hi]
  · intro w
    have h := digitSum_lt a b w
    unfold Window
    rw [ZMod.val_natCast_of_lt (show digitSum a b w < p by omega)]
    refine ⟨h, ?_⟩
    rw [digitSum, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
    exact a.property.2 w

omit [NeZero p] in
theorem joinDigits_val (hp : 2 * (N*L) ≤ p) (a : Grid d (Half (N := N))) (b : Block d L)
    (w : Finset (Fin d)) : ((joinDigits hp a b).val w).val = digitSum a b w :=
  ZMod.val_natCast_of_lt (by have h := digitSum_lt a b w; omega)

theorem join_split (hp : 2 * (N*L) ≤ p) (z : Grid d (Window (p := p) N L)) :
    joinDigits hp (splitDigits hp z).1 (splitDigits hp z).2 = z := by
  apply Subtype.ext
  funext w
  apply ZMod.val_injective p
  rw [joinDigits_val]
  exact recombine z w

omit [NeZero p] in
theorem split_join (hp : 2 * (N*L) ≤ p) (a : Grid d (Half (N := N))) (b : Block d L) :
    splitDigits hp (joinDigits hp a b) = (a,b) := by
  apply Prod.ext
  · apply Subtype.ext
    funext w
    change (((joinDigits hp a b).val w).val : ZMod N) = a.val w
    rw [joinDigits_val, digitSum, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero, ZMod.natCast_zmod_val]
  · apply Subtype.ext
    funext w
    apply Fin.ext
    change ((joinDigits hp a b).val w).val / N = (b.val w).val
    rw [joinDigits_val, digitSum, Nat.add_mul_div_left _ _ (NeZero.pos _),
      Nat.div_eq_of_lt (ZMod.val_lt _), zero_add]

def digitEquiv (d : ℕ) (hp : 2 * (N*L) ≤ p) :
    Grid d (Window (p := p) N L) ≃ Grid d (Half (N := N)) × Block d L where
  toFun := splitDigits hp
  invFun z := joinDigits hp z.1 z.2
  left_inv := join_split hp
  right_inv z := split_join hp z.1 z.2

#print axioms high_affine
#print axioms digitEquiv
end Cyclic.Gowers
