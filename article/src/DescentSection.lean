import DescentBlock

/-! Integer lifts of affine cubes and the carries of the fixed section. -/
noncomputable section
namespace Cyclic.Descent
open Coord Finset Partners.Strip Denom.Return
set_option autoImplicit false

variable {p j a m : ℕ} [NeZero p]

abbrev Slot (j : ℕ) := Option (Fin j)

def canon (x : H p j) (i : Fin j) : ℤ := (x i).val

def along (x : H p j) (h : Fin a → H p j) (u : Vertex a) (i : Fin j) : ℤ :=
  affine (canon x i) (fun t => canon (h t) i) u

lemma along_reduce (x : H p j) (h : Fin a → H p j) (u : Vertex a) (i : Fin j) :
    (along x h u i : ZMod p) = affine x h u i := by
  simp [along,affine,canon,Finset.sum_apply]

omit [NeZero p] in
lemma along_poly (x : H p j) (h : Fin a → H p j) (i : Fin j) :
    Poly 1 (fun u => (along x h u i : ℚ)) := by
  simp only [Poly,Rat.cast_intCast]
  exact BoolPoly.affine_poly _ _

def Carries (y : H p j) (n k : Fin j → ℤ) : Prop :=
  ∀ i, canon y i - n i = (p : ℤ) * k i

lemma carries (x : H p j) (h : Fin a → H p j) (u : Vertex a) :
    ∃ k, Carries (affine x h u) (along x h u) k := by
  have hd (i : Fin j) : (p : ℤ) ∣ canon (affine x h u) i - along x h u i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub,along_reduce]
    simp [canon]
  choose k hk using hd
  exact ⟨k,hk⟩

def fracCoord (p : ℕ) (n : Fin j → ℤ) (i : Fin j) : ℚ := (n i : ℚ) / p

omit [NeZero p] in
lemma frac_poly (x : H p j) (h : Fin a → H p j) (i : Fin j) :
    Poly 1 (fun u => fracCoord p (along x h u) i) := by
  simpa only [fracCoord,div_eq_inv_mul] using (along_poly x h i).scale (p : ℚ)⁻¹

lemma frac_bound (x : H p j) (i : Fin j) :
    |fracCoord p (canon x) i| ≤ (2:ℚ)^m := by
  have hp : 0 < (p:ℚ) := by exact_mod_cast NeZero.pos p
  have hi : ((x i).val : ℚ) ≤ (p:ℚ) := by exact_mod_cast (x i).val_lt.le
  simp only [fracCoord,canon,Int.cast_natCast]
  rw [abs_of_nonneg (by positivity)]
  exact ((div_le_one hp).mpr hi).trans (one_le_pow₀ (by norm_num))

lemma fract_bound (x : ℚ) : |Int.fract x| ≤ (2:ℚ)^m := by
  rw [abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one x).le.trans (one_le_pow₀ (by norm_num))

variable {y : H p j} {n k : Fin j → ℤ}

omit [NeZero p] in
lemma Carries.rat (h : Carries y n k) (i : Fin j) :
    (canon y i : ℚ) - (n i : ℚ) = (p:ℚ) * (k i : ℚ) := by
  exact_mod_cast h i

lemma Carries.frac (h : Carries y n k) (i : Fin j) :
    fracCoord p (canon y) i - fracCoord p n i = (k i : ℚ) := by
  rw [fracCoord,fracCoord,← sub_div, h.rat, mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne p)]

lemma Carries.frac_whole (h : Carries y n k) (i : Fin j) :
    Whole (fracCoord p (canon y) i - fracCoord p n i) := ⟨k i,h.frac i⟩

def cover (w x : H p j) (h : Fin a → H p j) (u : Vertex a) : J p j :=
  affine (slice w x) (fun t => rep (h t)) u

lemma cover_apply (w x : H p j) (h : Fin a → H p j) (u : Vertex a) (i : Fin j) :
    cover w x h u i = (along x h u i : ZMod (p^2)) + (p • rep w) i := by
  simp [cover,along,affine,canon,slice,rep,Finset.sum_apply]
  abel

def periodVector (p : ℕ) (k : Fin j → ℤ) : J p j := fun i => (k i : ZMod (p^2))

lemma Carries.slice_eq (w x : H p j) (h : Fin a → H p j) (u : Vertex a)
    (hc : Carries (affine x h u) (along x h u) k) :
    slice w (affine x h u) = cover w x h u + p • periodVector p k := by
  funext i
  have he := congrArg (fun z : ℤ => (z : ZMod (p^2))) (hc i)
  simp only [canon,Int.cast_sub,Int.cast_natCast,Int.cast_mul] at he
  rw [slice,Pi.add_apply,Pi.add_apply,cover_apply,Pi.smul_apply (f := periodVector p k),periodVector,nsmul_eq_mul (α := ZMod (p^2))]
  change (((affine x h u i).val : ZMod (p ^ 2)) + _) = _
  rw [← he]
  abel

#print axioms carries
#print axioms Carries.slice_eq

end Cyclic.Descent
