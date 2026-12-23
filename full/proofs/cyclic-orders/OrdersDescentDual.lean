import OrdersDescentSeparate
import OrdersTorusDefs
import SharpDescentBasis
import Mathlib.Topology.Separation.Connected

/-! Finitely generated subgroups of the dual of a compact connected group.
The character basis is integral and no clearing denominators is needed. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp Finset UnitAddTorus Module
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] {d : ℕ}

def charValue (χ : chars X) (x : X) : ℂ := (χ x).toCircle

lemma charValue_cont (χ : chars X) : Continuous (charValue χ) := by
  unfold charValue
  fun_prop

lemma charValue_norm (χ : chars X) (x : X) : ‖charValue χ x‖ = 1 := Circle.norm_coe _

lemma charValue_inj {a b : UnitAddCircle}
    (h : (a.toCircle : ℂ) = (b.toCircle : ℂ)) : a = b :=
  AddCircle.injective_toCircle one_ne_zero (Circle.ext h)

def coeff [MeasurableSpace X] (m : Measure X) (f : X → ℂ) (χ : chars X) : ℂ :=
  ∫ x, f x * conj (charValue χ x) ∂m

namespace Dual
def ev (x : X) : chars X →ₗ[ℤ] UnitAddCircle :=
  (AddMonoidHom.mk' (fun χ : chars X => χ x) (fun _ _ => rfl)).toIntLinearMap

theorem torsion_free [ConnectedSpace X] : Module.IsTorsionFree ℤ (chars X) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun r χ h => or_iff_not_imp_left.mpr fun hr => ?_
  have hr' : 0 < r.natAbs := Int.natAbs_pos.mpr hr
  have hzero : r.natAbs • χ = 0 := by
    rw [← natCast_zsmul, ← Int.abs_eq_natAbs]
    rcases le_total 0 r with hp | hp
    · rwa [abs_of_nonneg hp]
    · rw [abs_of_nonpos hp, neg_smul, h, neg_zero]
  have hf : (Set.range χ).Finite := by
    refine (Set.finite_range (fun i : Fin r.natAbs => (((i.val:ℝ) / r.natAbs * 1 : ℝ) :
      UnitAddCircle))).subset ?_
    rintro _ ⟨x,rfl⟩
    have hz : r.natAbs • χ x = 0 := by
      rw [← ContinuousAddMonoidHom.nsmul_apply, hzero]; rfl
    obtain ⟨i, hi, he⟩ := (AddCircle.nsmul_eq_zero_iff hr').mp hz
    exact ⟨⟨i,hi⟩, he⟩
  have hs := (isPreconnected_range χ.continuous).isDiscrete_iff_subsingleton.mp hf.isDiscrete
  exact DFunLike.ext _ _ fun x => hs (Set.mem_range_self x) ⟨0, map_zero χ⟩

def evalMap (a : Fin d → chars X) : X →ₜ+ Torus d where
  toFun x j := a j x
  map_zero' := funext fun i => map_zero (a i)
  map_add' x y := funext fun i => map_add (a i) x y
  continuous_toFun := continuous_pi fun i => (a i).continuous

def coord (π : X →ₜ+ Torus d) (i : Fin d) : chars X where
  toFun x := π x i
  map_zero' := by simp
  map_add' := by simp
  continuous_toFun := (continuous_apply i).comp π.continuous

def dual (π : X →ₜ+ Torus d) : Z d →ₗ[ℤ] chars X :=
  (AddMonoidHom.mk' (fun k : Z d => ∑ i, k i • coord π i)
    (fun a b => by simp only [Pi.add_apply, add_zsmul, sum_add_distrib])).toIntLinearMap

theorem value_dual (π : X →ₜ+ Torus d) (k : Z d) (x : X) :
    charValue (dual π k) x = mFourier k (π x) := by
  have he : (dual π k) x = ∑ i, k i • π x i := by
    change ev x (∑ i, k i • coord π i) = _
    rw [map_sum]
    exact sum_congr rfl fun i _ => map_smul (ev x) _ _
  rw [charValue, he, Readout.character_dot]

theorem detects {a : Fin d → chars X} (ha : LinearIndependent ℤ a)
    {k : Z d} (hk : k ≠ 0) : ∃ x, mFourier k (evalMap a x) ≠ 1 := by
  by_contra! hh
  have he : ∑ i, k i • a i = 0 := by
    change dual (evalMap a) k = 0
    apply DFunLike.ext
    intro x
    apply charValue_inj
    exact (value_dual _ _ _).trans ((hh x).trans (by simp))
  exact hk (funext (Fintype.linearIndependent_iff.mp ha k he))

theorem basis [ConnectedSpace X] (S : Finset (chars X)) :
    ∃ d : ℕ, ∃ a : Fin d → chars X, LinearIndependent ℤ a ∧
      ∀ x y, evalMap a x = evalMap a y → ∀ χ ∈ S, χ x = χ y := by
  let M := Submodule.span ℤ (S : Set (chars X))
  have : Module.IsTorsionFree ℤ (chars X) := torsion_free
  let b := Module.finBasis ℤ M
  let a := fun i => (b i).val
  refine ⟨_, a, b.linearIndependent.map' M.subtype (LinearMap.ker_eq_bot.mpr
    Subtype.val_injective), ?_⟩
  intro x y h χ hχ
  let c : M := ⟨χ, Submodule.subset_span hχ⟩
  have he : (ev x).comp M.subtype = (ev y).comp M.subtype :=
    b.ext fun i => congrFun h i
  exact DFunLike.congr_fun he c

#print axioms torsion_free
#print axioms basis
end Dual
end Cyclic.Orders.Toral
end
