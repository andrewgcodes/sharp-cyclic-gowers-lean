import OrdersControlMultiTower

/-! The multivariate difference defines a lattice-preserving homomorphism.
Box reduction then keeps every clock fixed, so evaluation at the origin
recovers the unsuspended point modulo the original lattice. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}

variable {T : Model m} (U : Tower G b T)
variable {γ : Vec b → Vec d}

namespace Tower

theorem flow (hg : Reg G γ) (hi : ∀ z, integral z → integral (γ z)) :
    ∃ h : (flat b 0).Hom T, (∀ x, U.time (h.toFun x) = x) ∧
      ∀ x t, U.ev (h.toFun x) t = difference G γ x t := by
  choose f ht he using fun x => U.build x _ (hg.difference_deg x)
  have hm (x y) : f (x+y) = T.mul (f x) (f y) := by
    refine U.ext (by rw [U.add,ht,ht,ht]) fun t => ?_
    rw [U.prod,ht,he,he,he]
    simp only [difference,G.assoc,G.inv_mul_cancel,add_assoc,add_comm y x]
  have hz : f 0 = 0 := by
    have hh := hm 0 0
    rw [zero_add] at hh
    exact (show f 0 = T.mul (T.inv (f 0)) (T.mul (f 0) (f 0)) by
      rw [T.inv_mul_cancel]).trans (by rw [← hh,T.inv_mul])
  have hl (n : ℕ) (x) (hx : (flat b 0).level n x) : T.level n (f x) := by
    by_cases h : n ≤ 1
    · exact T.level_mono h (T.level_one _)
    rw [show x = 0 from funext (fun i => hx i (lt_of_not_ge h)),hz]
    exact T.level_zero _
  refine ⟨⟨f,hm,hl,?_⟩,ht,he⟩
  intro x hx
  rw [U.lattice,ht]
  refine ⟨hx,fun t ht' => ?_⟩
  rw [he,difference]
  exact G.mul_integral (hi _ ((flat b 0).mul_integral ht' hx)) (G.inv_integral (hi _ ht'))

lemma box_time {y : Vec m} (hy : InBox y) : InBox (U.time y) := by
  intro i
  obtain ⟨j,_,hj⟩ := U.clock_coord i
  rw [hj]
  exact hy j

lemma box_clock {y y' : Vec m} (h : T.EquivMod y y') (ht : InBox (U.time y))
    (hy' : InBox y') : U.time y' = U.time y := by
  obtain ⟨z,hz,rfl⟩ := Model.equiv_iff.mp h
  have hy := U.box_time hy'
  rw [U.add] at hy ⊢
  exact ((flat b 0).box_unique ht hy ((flat b 0).equiv_mul ((U.lattice z).mp hz).1 _)).symm

lemma box_eval {y y' : Vec m} (h : T.EquivMod y y') (ht : U.time y' = U.time y) :
    G.EquivMod (U.ev y' 0) (U.ev y 0) := by
  obtain ⟨z,hz,rfl⟩ := Model.equiv_iff.mp h
  rw [U.add] at ht
  have hz' := add_left_cancel (ht.trans (add_zero _).symm)
  rw [U.prod,hz',add_zero]
  exact (G.equiv_mul (((U.lattice z).mp hz).2 _ integral_zero) _).symm

end Tower

variable {N : ℕ} [NeZero N]

def frac (x : Fin b → ZMod N) : Vec b := fun i => (x i).val / (N:ℝ)

lemma frac_box (x : Fin b → ZMod N) : InBox (frac x) := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  intro i
  exact ⟨by unfold frac; positivity,(div_lt_one hN).mpr (Nat.cast_lt.mpr (x i).val_lt)⟩

lemma frac_poly (N b : ℕ) [NeZero N] :
    (flat b 0).Polynomial (frac (N := N) (b := b)) := by
  intro a x h
  let l : (Fin b → ZMod N) → I b := fun y i => (y i).val
  let u : I b → Vec b := fun n i => (n i : ℝ) / N
  refine ⟨fun w => u (affine (l x) (fun j => l (h j)) w),?_,?_⟩
  · apply (Model.cube_iff ..).mpr
    intro i
    have ha := Coord.BoolPoly.affine_poly (l x i) (fun j => l (h j) i)
    simpa only [affine,Finset.sum_apply,Pi.add_apply,u,div_eq_inv_mul] using!
      (Coord.BoolPoly.grading a).scale (N:ℝ)⁻¹ ha
  intro w
  let z := affine (l x) (fun j => l (h j)) w
  let y := affine x h w
  have hy (i) : (z i : ZMod N) = ((l y i : ℤ) : ZMod N) := by
    simp [z,y,l,affine,Finset.sum_apply]
  choose m hm using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub (z i) (l y i) N).mp (hy i)
  apply Model.equiv_iff.mpr
  refine ⟨atZ m,fun i => ⟨m i,rfl⟩,funext fun i => ?_⟩
  change (z i : ℝ) / N + m i = (l y i : ℝ) / N
  have hh : (l y i : ℝ) - (z i : ℝ) = (N:ℝ) * m i := by exact_mod_cast hm i
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp
  linarith

theorem Tower.realize (N : ℕ) [NeZero N] (hg : Reg G γ)
    (hi : ∀ z, integral z → integral (γ z)) :
    ∃ y : (Fin b → ZMod N) → Vec m, T.Polynomial y ∧ (∀ x, ‖y x‖ ≤ 1) ∧
      (∀ x, U.time (y x) = frac x) ∧ ∀ x, G.EquivMod (U.ev (y x) 0) (γ (frac x)) := by
  obtain ⟨h,ht,he⟩ := U.flow hg hi
  choose y hy hb using fun x => T.fundamental (h.toFun (frac (N := N) x))
  have hc (x) := U.box_clock (hy x) (by rw [ht];exact frac_box _) (hb x)
  refine ⟨y,(h.polynomial (frac_poly N b)).congr hy,fun x => (hb x).norm_le,
    fun x => (hc x).trans (ht _),fun x => ?_⟩
  have hu := U.box_eval (hy x) (hc x)
  rw [he,difference,zero_add] at hu
  exact hu.trans (G.equiv_mul (G.inv_integral (hi _ integral_zero)) _).symm

#print axioms Tower.realize
end Cyclic.Orders.Agreement.Multi
end
