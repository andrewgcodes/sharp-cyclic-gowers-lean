import U3DescentOrbit

/-! Affine restriction of the point with reduced horizontal coordinates,
followed by one common change of generator for every decoder. -/
noncomputable section
namespace Cyclic.U3.Guess
open Coord
set_option autoImplicit false

variable {p d m : ℕ} [NeZero p]

def clock (y : ZMod p) := (y.val:ℝ) / p

def reduced (β : Vec d) (s : Fin d → ℤ) (x : ZMod p) : Vec d :=
  fun i => Int.fract (Denom.affine β s x i)

def site (C : ℝ) (α β : Vec d) (s : Fin d → ℤ) (x y : ZMod p) :=
  point C α (reduced β s x) (clock y)

lemma clock_range (y : ZMod p) : 0 ≤ clock y ∧ clock y < 1 := by
  have hp : (0:ℝ) < p := by exact_mod_cast NeZero.pos p
  exact ⟨by unfold clock; positivity,(div_lt_one hp).mpr (Nat.cast_lt.mpr y.val_lt)⟩

omit [NeZero p] in
lemma reduced_range (β : Vec d) (s : Fin d → ℤ) (x : ZMod p) (i : Fin d) :
    0 ≤ reduced β s x i ∧ reduced β s x i < 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

lemma clock_period (x : ZMod p) : (p:ℝ) * clock x = x.val := by
  rw [clock,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne p)]

lemma clock_line (x u t : ZMod p) :
    ∃ k : ℤ, clock (x+t*u) - (clock x + t.val * clock u) = (k:ℝ) := by
  have hd : (p:ℤ) ∣ ((x+t*u).val:ℤ) - ((x.val:ℤ) + t.val * (u.val:ℤ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simp
  obtain ⟨k,hk⟩ := hd
  have h : ((x+t*u).val:ℝ) - ((x.val:ℝ) + t.val * (u.val:ℝ)) = p * (k:ℝ) := by
    exact_mod_cast hk
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne p : (p:ℝ) ≠ 0)
  rw [mul_sub,mul_add,clock_period,clock_period,mul_left_comm (p:ℝ),clock_period]
  exact h

def slope (s : Fin d → ℤ) (x : ZMod p) : Vec d := fun i => (s i:ℝ) * clock x

lemma reduced_line (β : Vec d) (s : Fin d → ℤ) (x u t : ZMod p) :
    integral (reduced β s (x+t*u) - (Denom.affine β s x + fun i => t.val * slope s u i)) := by
  obtain ⟨k,hk⟩ := clock_line x u t
  intro i
  refine ⟨s i * k - ⌊Denom.affine β s (x+t*u) i⌋,?_⟩
  rw [Pi.sub_apply,Pi.add_apply,reduced,Int.fract,Int.cast_sub,Int.cast_mul,← hk]
  simp only [slope,Denom.affine,clock]
  ring

lemma linear_step (C : ℝ) (α : Vec d) (s : Fin d → ℤ) (u v : ZMod p) :
    H.Linear p (point C α (slope s u) (clock v)) := by
  rw [H.Linear,point_pow]
  apply point_lattice
  · intro i
    refine ⟨s i * (u.val:ℤ),?_⟩
    dsimp only [slope]
    rw [mul_left_comm (p:ℝ),clock_period,Int.cast_mul,Int.cast_natCast]
  · exact ⟨v.val,by rw [clock_period,Int.cast_natCast]⟩

theorem site_line (C : ℝ) (α β : Vec d) (s : Fin d → ℤ) (x u y v t : ZMod p) :
    H.EquivMod
      (point C α (Denom.affine β s x) (clock y) * (point C α (slope s u) (clock v))^t.val)
      (site C α β s (x+t*u) (y+t*v)) := by
  rw [point_pow,← point_add]
  exact point_equiv C α (reduced_line β s x u t) (clock_line y v t)

theorem common_site {ι : Type} {L : ℝ} (hL : 0 ≤ L) (hd : dim d ≤ m) (hcost : L*3 ≤ 2^m)
    (C : ℝ) (α β : Vec d) (s : Fin d → ℤ) (F : ι → H (dim d) → ℂ)
    (hF : ∀ i, H.Decoder 1 L (F i)) :
    Common (p := p) m (fun i x y => F i (site C α β s x y)) := by
  intro x u y v
  let q := point C α (Denom.affine β s x) (clock y)
  obtain ⟨g,hg,h⟩ := H.offset q _ (linear_step C α s u v)
  choose G hG he using fun i => h (hF i) hL
  refine ⟨_,hd,g,hg,G,fun i => (hG i).mono le_rfl hcost,?_⟩
  intro i t
  exact (he i t.val).trans ((hF i).eq (site_line C α β s x u y v t))

#print axioms linear_step
#print axioms site_line
#print axioms common_site

end Cyclic.U3.Guess
