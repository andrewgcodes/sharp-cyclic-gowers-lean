import OrdersCoordExactFourGrid
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Quotient by the passive subspace with short integral rounding.
The quotient norm keeps both the projection and its active readout
contractive. Reconstruction only has to be linear. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Grid
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {m r h u p : ℕ} {T : ℝ}

structure Cut (m r h u : ℕ) (T : ℝ) where
  Y : Space m r →ₗ[ℝ] Vec h
  b : Vec r →ₗ[ℝ] Vec u
  approx : ∀ v, Y (0,v) = 0 → b v = 0 → ∃ z : Vec r, Coord.integral z ∧
    Y (0,z) = 0 ∧ b z = 0 ∧ ‖v-z‖ ≤ T

private theorem factor {X Y Z : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] (f : X →ₗ[ℝ] Y) (g : X →ₗ[ℝ] Z)
    (hk : f.ker ≤ g.ker) : ∃ L : Y →ₗ[ℝ] Z, ∀ x, L (f x) = g x := by
  obtain ⟨L,hL⟩ := ((f.ker.liftQ g hk).comp f.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨L,fun x => ?_⟩
  have h := LinearMap.congr_fun hL (f.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    Submodule.liftQ_apply,Submodule.subtype_apply,LinearMap.quotKerEquivRange_apply_mk] using h

namespace Cut
variable (C : Cut m r h u T) (γ : Fin m → ZMod p) (χ : Fin r → ZMod p)

def obs : Space m r →ₗ[ℝ] Vec (m+u) where
  toFun x := Fin.append x.1 (C.b x.2)
  map_add' := by
    intro x y
    ext i
    cases i using Fin.addCases <;> simp
  map_smul' := by
    intro a x
    ext i
    cases i using Fin.addCases <;> simp

lemma obs_zero {x : Space m r} : C.obs x = 0 ↔ x.1 = 0 ∧ C.b x.2 = 0 := by
  constructor
  · intro he
    constructor
    · ext i
      simpa [obs] using congrFun he (Fin.castAdd u i)
    · ext i
      simpa [obs] using congrFun he (Fin.natAdd m i)
  rintro ⟨h,h'⟩
  ext i
  cases i using Fin.addCases <;> simp [obs,h,h']

def K : Submodule ℝ (Space m r) := C.Y.ker ⊓ C.obs.ker

lemma mem_K {x : Space m r} : x ∈ C.K ↔ C.Y x = 0 ∧ x.1 = 0 ∧ C.b x.2 = 0 := by
  rw [K,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.mem_ker,obs_zero]

abbrev Q := Space m r ⧸ C.K

instance closed : IsClosed (C.K : Set (Space m r)) := C.K.closed_of_finiteDimensional

def read : C.Q →ₗ[ℝ] Vec m :=
  C.K.liftQ (LinearMap.fst ℝ _ _) (fun _ hx => (C.mem_K.mp hx).2.1)

@[simp] lemma read_mk (x : Space m r) : C.read (C.K.mkQ x) = x.1 := rfl

lemma read_le (x : C.Q) : ‖C.read x‖ ≤ ‖x‖ := by
  by_contra! h
  obtain ⟨y,he,hy⟩ := Submodule.Quotient.norm_mk_lt x (sub_pos.mpr h)
  have ht : y.1 = C.read x := (C.read_mk y).symm.trans (congrArg C.read he)
  have hu := norm_fst_le y
  rw [ht] at hu
  linarith

theorem lift_map : ∃ L : Vec (m+u) →ₗ[ℝ] C.Q, ∀ x, C.Y x = 0 → L (C.obs x) = C.K.mkQ x := by
  have hk : (C.obs.comp C.Y.ker.subtype).ker ≤ (C.K.mkQ.comp C.Y.ker.subtype).ker := by
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero C.K).mpr ⟨x.property,hx⟩
  obtain ⟨L,hL⟩ := factor _ _ hk
  exact ⟨L,fun x hx => hL ⟨x,hx⟩⟩

def projected : Submodule ℤ C.Q :=
  (lattice γ χ ⊓ C.Y.ker.restrictScalars ℤ).map (C.K.mkQ.restrictScalars ℤ)

lemma mem_projected {x : C.Q} :
    x ∈ C.projected γ χ ↔ ∃ y ∈ lattice γ χ, C.Y y = 0 ∧ C.K.mkQ y = x := by
  constructor
  · rintro ⟨y,⟨hy,hz⟩,he⟩
    exact ⟨y,hy,hz,he⟩
  rintro ⟨y,hy,hz,he⟩
  exact ⟨y,⟨hy,hz⟩,he⟩

theorem dimension :
    finrank ℝ (Submodule.span ℝ (C.projected γ χ : Set C.Q)) ≤ m+u := by
  obtain ⟨L,hL⟩ := C.lift_map
  have h : Submodule.span ℝ (C.projected γ χ : Set C.Q) ≤ L.range := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨y,_,hz,rfl⟩ := (C.mem_projected γ χ).mp hx
    exact ⟨C.obs y,hL y hz⟩
  exact (Submodule.finrank_mono h).trans (L.finrank_range_le.trans_eq (by simp [Vec]))

lemma round {x : Space m r} (hx : x ∈ C.K) :
    ∃ y ∈ lattice γ χ, y ∈ C.K ∧ ‖x-y‖ ≤ T := by
  obtain ⟨x,v⟩ := x
  obtain ⟨hy,hx,hb⟩ := C.mem_K.mp hx
  change x = 0 at hx
  subst x
  obtain ⟨z,hz,hs,ht,he⟩ := C.approx v hy hb
  refine ⟨(0,z),int_mem Coord.integral_zero hz,C.mem_K.mpr ⟨hs,rfl,ht⟩,?_⟩
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    max_eq_right (norm_nonneg _)] using he

theorem lift {x : C.Q} (hx : x ∈ C.projected γ χ) :
    ∃ y ∈ lattice γ χ, C.Y y = 0 ∧ C.K.mkQ y = x ∧ ‖y‖ ≤ ‖x‖+1+T := by
  obtain ⟨w,hw,hw',rfl⟩ := (C.mem_projected γ χ).mp hx
  obtain ⟨v,he,hv⟩ := Submodule.Quotient.norm_mk_lt (C.K.mkQ w) (by norm_num : (0:ℝ) < 1)
  have hs : w-v ∈ C.K := (Submodule.Quotient.eq C.K).mp he.symm
  obtain ⟨a,ha,hK,hsub⟩ := C.round γ χ hs
  refine ⟨w-a,(lattice γ χ).sub_mem hw ha,?_,?_,?_⟩
  · rw [map_sub,hw',(C.mem_K.mp hK).1,sub_zero]
  · rw [map_sub,show C.K.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero C.K).mpr hK,sub_zero]
  rw [show w-a = v+(w-v-a) by abel]
  exact (norm_add_le _ _).trans (add_le_add hv.le hsub)

theorem finite [NeZero p] (R : ℝ) : {x : C.Q | x ∈ C.projected γ χ ∧ ‖x‖ ≤ R}.Finite := by
  apply ((Grid.finite γ χ (R+1+T)).image C.K.mkQ).subset
  rintro x ⟨hx,hr⟩
  obtain ⟨y,hy,_,he,hb⟩ := C.lift γ χ hx
  exact ⟨y,⟨hy,hb.trans (by linarith)⟩,he⟩

end Cut
#print axioms Cut.dimension
#print axioms Cut.lift
#print axioms Cut.finite
end Cyclic.Orders.NearFour.Exact.Grid
