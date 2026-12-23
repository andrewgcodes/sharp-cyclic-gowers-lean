import OrdersCoefficientsNearFourDefs

/-! Retain the real readout exactly and reduce the residue modulo the
specified subspace and the integer lattice. Each slot has its own
positive scale, with no upper bound on its denominator. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Slope
open scoped Classical BigOperators
set_option autoImplicit false
variable {r m : ℕ}

def fibre (W : Submodule ℝ (Vec r)) (m : ℕ) : AddSubgroup (Fin m → Y r) where
  carrier := {y | ∀ i, (y i).1 = 0 ∧ ∃ w ∈ W, Coord.integral ((y i).2+w)}
  zero_mem' := fun _ => ⟨rfl,0,W.zero_mem,by simp⟩
  neg_mem' := by
    intro y hy i
    obtain ⟨he,w,hw,hz⟩ := hy i
    refine ⟨by simp [he],-w,W.neg_mem hw,?_⟩
    simpa only [Pi.neg_apply,Prod.snd_neg,neg_add,zero_sub] using Coord.integral_zero.sub hz
  add_mem' := by
    intro y y' hy hy' i
    obtain ⟨he,w,hw,hz⟩ := hy i
    obtain ⟨he',w',hw',hz'⟩ := hy' i
    refine ⟨by simp [he,he'],w+w',W.add_mem hw hw',?_⟩
    simp only [Pi.add_apply,Prod.snd_add,add_add_add_comm (y i).2]
    simpa only [zero_sub,sub_neg_eq_add] using hz.sub (Coord.integral_zero.sub hz')

def push (U : Vec r) (b : Fin m → ℝ) : Vec (m*r) →+ (Fin m → Y r) :=
  AddMonoidHom.mk' (fun z i =>
    let v := b i • (fun j => z (finProdFinEquiv (i,j)))
    (Slope.read U v,v)) (by
      intro z z'
      funext i
      have hh : (fun j : Fin r => (z+z') (finProdFinEquiv (i,j))) =
          (fun j => z (finProdFinEquiv (i,j))) + fun j => z' (finProdFinEquiv (i,j)) := rfl
      dsimp only
      rw [hh,smul_add,map_add]
      rfl)

def pushMod (U : Vec r) (W : Submodule ℝ (Vec r)) (b : Fin m → ℝ) :=
  (QuotientAddGroup.mk' (fibre W m)).comp (push U b)

lemma close_iff {b : Fin m → ℝ} (hb : ∀ i, 0 < b i) {R : ℝ} (hR : 0 ≤ R)
    (U : Vec r) (W : Submodule ℝ (Vec r)) (y : Fin m → Y r) :
    Close (pushMod U W b) R (QuotientAddGroup.mk' (fibre W m) y) ↔
      ∀ i, Slope.Small U W (b i * R) (y i) := by
  have heq (z : Vec (m*r)) : pushMod U W b z = QuotientAddGroup.mk' (fibre W m) y ↔
      ∀ i, let v := b i • (fun j => z (finProdFinEquiv (i,j)))
           Slope.read U v = (y i).1 ∧ ∃ w ∈ W, Coord.integral (v+w-(y i).2) := by
    rw [pushMod,AddMonoidHom.comp_apply,← sub_eq_zero,← map_sub,
      QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
    change (∀ i, ((push U b z-y) i).1 = 0 ∧
      ∃ w ∈ W, Coord.integral (((push U b z-y) i).2+w)) ↔ _
    simp only [push,AddMonoidHom.mk'_apply,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,
      sub_eq_zero,sub_add_eq_add_sub]
  constructor
  · rintro ⟨z,hz,he⟩ i
    refine ⟨_,?_,(heq z).mp he i⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hb i)]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hR).mpr
      (fun j => (norm_le_pi_norm z _).trans hz)) (hb i).le
  · intro h
    unfold Slope.Small at h
    choose v hv he using h
    let z := fun a : Fin (m*r) => ((b (finProdFinEquiv.symm a).1)⁻¹ •
      v (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2
    refine ⟨z,(pi_norm_le_iff_of_nonneg hR).mpr ?_,(heq z).mpr ?_⟩
    · intro a
      let i := (finProdFinEquiv.symm a).1
      apply (norm_le_pi_norm ((b i)⁻¹ • v i) _).trans
      rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (hb i),inv_mul_le_iff₀ (hb i)]
      exact hv i
    · intro i
      have hz : (fun j : Fin r => z (finProdFinEquiv (i,j))) = (b i)⁻¹ • v i := by
        funext j
        simp only [z,Equiv.symm_apply_apply]
      dsimp only
      rw [hz,smul_inv_smul₀ (hb i).ne']
      exact he i

#print axioms close_iff
end Cyclic.Orders.NearFour.Metric
end
