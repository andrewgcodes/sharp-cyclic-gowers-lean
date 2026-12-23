import OrdersUnitsDilation

/-! Compact representatives for a rational subgroup. At layer n,
round in a fixed rational basis for its intersection with that layer.
After moving the integer part to the right and the bounded part to
the left, the logarithm of the remaining factor has level n+1. -/
noncomputable section
namespace Cyclic.Orders.Nil.Units.Cover
open Sharp.Vertical
set_option autoImplicit false
variable {d e : ℕ} {U : Model e} {G : Model d} (P : Cover U G)

def Reps (n : ℕ) : Prop :=
  ∃ C : Set (Vec e), IsCompact C ∧ (∀ x ∈ C, P.Inside x) ∧
    ∀ x, P.Inside x → U.level n x → ∃ y ∈ C, U.EquivMod x y

lemma higher {n : ℕ} {x v z : Vec e} (hx : x = v+z) (hv : U.level n v)
    (hz : U.level n z) :
    U.level (n+1) (U.mul (U.inv (U.exp v)) (U.mul (U.exp x) (U.inv (U.exp z)))) := by
  rw [← U.log_level,U.log_mul,U.log_inv,U.log_exp,U.log_mul,U.log_inv,U.log_exp,U.log_exp]
  have hx' : U.level n x := by
    intro i hi
    rw [hx,Pi.add_apply,hv i hi,hz i hi,add_zero]
  have hn : U.level n (-z) := by
    intro i hi
    rw [Pi.neg_apply,hz i hi,neg_zero]
  have ha (i : Fin e) (hi : U.w i < n+1) :
      U.logMul x (-z) i = v i := by
    have h := sub_eq_zero.mp (U.cross_vanish (U.logMul_law i) (U.level_one x) hn (by omega))
    rw [h,hx,Pi.add_apply,Pi.neg_apply,add_neg_cancel_right]
  have hv' : U.level n (U.logMul x (-z)) :=
    fun i hi => (ha i (by omega)).trans (hv i hi)
  intro i hi
  have h := sub_eq_zero.mp (U.cross_vanish (U.logMul_law i) (U.level_one (-v)) hv' (by omega))
  rw [h,ha i hi,Pi.neg_apply,neg_add_cancel]

lemma lower (n : ℕ) (h : P.Reps (n+1)) : P.Reps n := by
  obtain ⟨C,hC,hS,hrep⟩ := h
  let V := P.S ⊓ U.layerQ n
  obtain ⟨A⟩ := U.columns V
  let R := Module.finrank ℚ V
  let f : Vec R → Vec e := extendQ A.φ
  have hmem (t : Vec R) : f t ∈ realSpace P.S ∧ U.level n (f t) := by
    have hh : f t ∈ realSpace (P.S ⊓ U.layerQ n) := A.mem_real t
    rwa [realSpace_inf,Submodule.mem_inf,U.mem_layerQ] at hh
  let j : Vec R × Vec e → Vec e := fun p => U.mul (U.exp (f p.1)) p.2
  have hj : Continuous j := U.continuous_mul.comp ((U.smooth_exp.continuous.comp
    ((extendQ A.φ).continuous_of_finiteDimensional.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨j '' (Metric.closedBall 0 1 ×ˢ C),((isCompact_closedBall _ _).prod hC).image hj,?_,?_⟩
  · rintro _ ⟨⟨t,c⟩,⟨_,hc⟩,rfl⟩
    exact P.mul (by rw [Inside,U.log_exp];exact (hmem t).1) (hS c hc)
  intro x hx hl
  have hlog : U.log x ∈ (extendQ A.φ).range := by
    rw [A.range_real,show V = P.S ⊓ U.layerQ n from rfl,realSpace_inf,Submodule.mem_inf,U.log_mem_layerQ]
    exact ⟨hx,hl⟩
  obtain ⟨t,ht⟩ := hlog
  let a : Vec R := fun i => ⌊t i⌋
  let b := t - a
  have hb : InBox b := fun i => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have hab : U.log x = f b + f a := by
    change f t = U.log x at ht
    exact ht.symm.trans (by change f t = f (t-a) + f a; rw [← map_add,sub_add_cancel])
  have hb' : P.Inside (U.exp (f b)) := by rw [Inside,U.log_exp];exact (hmem b).1
  have ha' : P.Inside (U.exp (f a)) := by rw [Inside,U.log_exp];exact (hmem a).1
  have hi : integral (U.inv (U.exp (f a))) :=
    U.inv_integral (A.lattice a (fun i => ⟨⌊t i⌋,rfl⟩))
  have hh := higher hab (hmem b).2 (hmem a).2
  rw [U.exp_log] at hh
  obtain ⟨y,hy,he⟩ := hrep _ (P.mul (P.inv hb') (P.mul hx (P.inv ha'))) hh
  refine ⟨j (b,y),⟨(b,y),⟨?_,hy⟩,rfl⟩,?_⟩
  · simpa only [Metric.mem_closedBall,dist_zero_right] using hb.norm_le
  have he' := he.mul_left (U.exp (f b))
  rw [U.mul_inv_cancel] at he'
  exact (U.equiv_mul hi x).trans he'

theorem compact_reps :
    ∃ C : Set (Vec e), IsCompact C ∧ (∀ x ∈ C, P.Inside x) ∧
      ∀ x, P.Inside x → ∃ y ∈ C, U.EquivMod x y := by
  have aux (m i : ℕ) (h : U.step+1 ≤ m+i) : P.Reps i := by
    induction m generalizing i with
    | zero =>
      refine ⟨{0},isCompact_singleton,fun x hx => ?_,fun x _ hx => ?_⟩
      · rw [Set.mem_singleton_iff.mp hx]
        exact P.zero
      rw [U.level_end (U.level_mono (by omega) hx)]
      exact ⟨0,rfl,.refl _⟩
    | succ m ih => exact P.lower i (ih (i+1) (by omega))
  obtain ⟨C,hC,hS,hrep⟩ := aux U.step 1 le_rfl
  exact ⟨C,hC,hS,fun x hx => hrep x hx (U.level_one x)⟩

#print axioms compact_reps
end Cyclic.Orders.Nil.Units.Cover
end
