import SharpCoordFlatDefs

/-! Restricting a character to the subtorus loses its real coordinate.
The sixfold parametrization leaves the annihilator unchanged. -/
noncomputable section
namespace Cyclic.Sharp.Flat
open MeasureTheory Filter UnitAddTorus
open scoped Classical Matrix ComplexConjugate
set_option autoImplicit false
variable {d m s r : ℕ} {M : Matrix (Fin m) (Fin d) ℤ}
  (i : Primitive d s) (j : Primitive s r) {f : Ext M → ℂ}

theorem torus_nsmul (a : Coord.Vec r) (n : ℕ) :
    Ext.torus (n • a) = n • Ext.torus a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,Ext.torus_add,ih,succ_nsmul]

theorem mFourier_nsmul (l : Z r) (w : Torus r) (n : ℕ) :
    mFourier l (n • w) = mFourier (n • l) w := by
  induction n with
  | zero => simp [torus_char_zero,mFourier_zero]
  | succ n ih => rw [succ_nsmul,torus_char_add,ih,succ_nsmul,mFourier_add]

variable (hi : ∀ n, M *ᵥ i.iz n = 0)
include hi

theorem matrix_zero (x : Coord.Vec s) :
    M.map (fun z => (z:ℝ)) *ᵥ i.re x = 0 := by
  have he : (M.map (fun z => (z:ℝ))).mulVecLin.comp i.re = 0 := by
    apply Split.lattice_unique
    intro n
    change M.map (fun z => (z:ℝ)) *ᵥ i.re (Vertical.realZ n) = 0
    rw [i.cast]
    have hh : M.map (fun z => (z:ℝ)) *ᵥ Vertical.realZ (i.iz n) =
        Split.cast (M *ᵥ i.iz n) :=
      funext fun k => ((Int.castRingHom ℝ).map_mulVec M (i.iz n) k).symm
    rw [hh,hi,Split.cast_zero]
  exact LinearMap.congr_fun he x

lemma z_real (a : Coord.Vec s) :
    z M i (Ext.torus a) = Ext.lift M (i.re a,0) := by
  have he := Ext.lift_shift M (i.re (Ext.rep (Ext.torus a))) 0 (i.iz (Ext.floorTuple a))
  rw [hi,add_zero] at he
  have h := congrArg i.re (Split.split_rep a)
  change i.re (Ext.rep (Ext.torus a) + Vertical.realZ (Ext.floorTuple a)) = i.re a at h
  rw [map_add,i.cast] at h
  unfold z v
  exact he.symm.trans (congrArg (fun b => Ext.lift M (b,0)) h)

lemma z_add (t u : Torus s) : z M i (t+u) = z M i t + z M i u := by
  have h := z_real i hi (Ext.rep t+Ext.rep u)
  rw [Ext.torus_add,Ext.torus_rep,Ext.torus_rep,map_add] at h
  rw [h]
  unfold z v
  rw [← map_add (Ext.lift M),Prod.mk_add_mk,add_zero]

lemma J_eq_z (w : Torus r) : J M i j w = z M i (j.torus ((6:ℕ) • w)) := by
  have he := z_real i hi (j.re ((6:ℕ) • Ext.rep w))
  rw [← j.torus_real,torus_nsmul,Ext.torus_rep] at he
  exact he.symm

theorem char_z (ξ : Ext.Dual M) (t : Torus s) :
    Ext.char ξ (z M i t) = mFourier (i.dual ξ.label) t := by
  have h := Ext.char_lift M (i.re (Ext.rep t)) 0 (Ext.rep ξ.base) ξ.label
  rw [Ext.lift_rep,Ext.pair,matrix_zero i hi,zero_dotProduct,sub_zero,
    show Twist.dot 0 (Ext.rep ξ.base) = 0 by simp [Twist.dot],add_zero] at h
  rw [i.dual_char]
  exact h.trans (Twist.mFourier_dot ξ.label (i.re (Ext.rep t))).symm

theorem char_J (ξ : Ext.Dual M) (w : Torus r) :
    Ext.char ξ (J M i j w) = mFourier ((6:ℕ) • j.dual (i.dual ξ.label)) w := by
  rw [J_eq_z i j hi,char_z i hi,← j.dual_char,mFourier_nsmul]

theorem integral_char_J (ξ : Ext.Dual M) :
    (∫ w, Ext.char ξ (J M i j w) ∂haar r) =
      if j.dual (i.dual ξ.label) = 0 then (1:ℂ) else 0 := by
  simp only [char_J i j hi,torus_integral_char]
  have h (l : Z r) : (6 : ℕ) • l = 0 ↔ l = 0 := by
    rw [smul_eq_zero]
    simp
  simp only [h]

#print axioms z_add
#print axioms char_J
#print axioms integral_char_J
end Cyclic.Sharp.Flat
