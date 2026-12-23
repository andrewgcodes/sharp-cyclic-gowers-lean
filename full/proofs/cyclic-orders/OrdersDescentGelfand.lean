import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.CompactOpen

/-! Continuous characters from a representation. The unitary representation need
only be continuous in norm after multiplication by one commuting operator. -/
noncomputable section
namespace Cyclic.Orders.Toral
open WeakDual
open scoped Classical ComplexConjugate
set_option autoImplicit false

abbrev chars (X : Type) [AddCommGroup X] [TopologicalSpace X] := X →ₜ+ UnitAddCircle

namespace Separation
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] {x y : X}

theorem unit_char (g : X → ℂ) (hg : Continuous g) (hz : g 0 = 1)
    (ha : ∀ x y, g (x+y) = g x * g y) (hn : ∀ x, ‖g x‖ = 1) (hne : g x ≠ g y) :
    ∃ χ : chars X, χ x ≠ χ y := by
  let f : X → Circle := fun z => ⟨g z, mem_sphere_zero_iff_norm.mpr (hn z)⟩
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  have hf : Continuous f := hg.subtype_mk _
  have he (z : X) : (e.symm (f z)).toCircle = f z := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact e.apply_symm_apply (f z)
  let χ : chars X :=
    { toFun := fun z => e.symm (f z)
      map_zero' := by
        apply AddCircle.injective_toCircle one_ne_zero
        rw [he, AddCircle.toCircle_zero]
        exact Circle.ext hz
      map_add' := by
        intro a b
        apply AddCircle.injective_toCircle one_ne_zero
        rw [he, AddCircle.toCircle_add, he, he]
        exact Circle.ext (ha a b)
      continuous_toFun := e.symm.continuous.comp hf }
  exact ⟨χ, fun h => hne (congrArg (fun z : Circle => (z : ℂ)) (e.symm.injective h))⟩

theorem commutative {A : Type} [CommCStarAlgebra A] (u : X → A) (c : A)
    (hz : u 0 = 1) (ha : ∀ x y, u (x+y) = u x * u y) (hs : ∀ x, star (u x) = u (-x))
    (hc : Continuous fun z => u z * c) (hne : u x * c ≠ u y * c) :
    ∃ χ : chars X, χ x ≠ χ y := by
  obtain ⟨φ, hp⟩ : ∃ φ : characterSpace ℂ A, φ (u x * c) ≠ φ (u y * c) := by
    by_contra! hn
    exact hne ((gelfandTransform_isometry A).injective (ContinuousMap.ext hn))
  rw [map_mul, map_mul] at hp
  have hφ : φ c ≠ 0 := by intro h; simp [h] at hp
  have hg : Continuous fun z => φ (u z) := by
    have ht : Continuous (fun z => φ (u z * c) / φ c) :=
      ((map_continuous φ).comp hc).div_const _
    simpa only [map_mul, mul_div_cancel_right₀ _ hφ] using ht
  refine unit_char (fun z => φ (u z)) hg (by rw [hz, map_one]) (fun a b => by rw [ha, map_mul])
    (fun z => ?_) (fun h => hp (congrArg (· * φ c) h))
  have he : u z * star (u z) = 1 := by rw [hs, ← ha, add_neg_cancel, hz]
  have ht := congrArg φ he
  rw [map_mul, map_star, map_one, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at ht
  have hn : ‖φ (u z)‖^2 = 1 := by exact_mod_cast ht
  nlinarith [norm_nonneg (φ (u z))]

open scoped IsMulCommutative in
theorem spectral {A : Type} [CStarAlgebra A] (u : X → A) (c : A)
    (hz : u 0 = 1) (ha : ∀ x y, u (x+y) = u x * u y) (hs : ∀ x, star (u x) = u (-x))
    (hc : star c = c) (hu : ∀ z, u z * c = c * u z)
    (ht : Continuous fun z => u z * c) (hne : u x * c ≠ u y * c) :
    ∃ χ : chars X, χ x ≠ χ y := by
  let s := insert c (Set.range u)
  have hcomm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro a (rfl | ⟨a, rfl⟩) b (rfl | ⟨b, rfl⟩)
    · rfl
    · exact (hu _).symm
    · exact hu _
    · rw [← ha, ← ha, add_comm]
  have hstar : ∀ b ∈ s, star b ∈ s := by
    rintro b (rfl | ⟨b, rfl⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨-b, (hs b).symm⟩
  let S := (StarAlgebra.adjoin ℂ s).topologicalClosure
  have : IsClosed (S : Set A) := (StarAlgebra.adjoin ℂ s).isClosed_topologicalClosure
  have : IsMulCommutative (StarAlgebra.adjoin ℂ s) :=
    StarAlgebra.isMulCommutative_adjoin ℂ hcomm fun a h b hb => hcomm a h _ (hstar b hb)
  let _ : CommRing S := (StarAlgebra.adjoin ℂ s).commRingTopologicalClosure mul_comm
  let _ : CommCStarAlgebra S := {}
  have him : s ⊆ (S : Set A) := fun a h =>
    (StarAlgebra.adjoin ℂ s).le_topologicalClosure (StarAlgebra.subset_adjoin ℂ s h)
  let U : X → S := fun a => ⟨u a, him (Or.inr ⟨a,rfl⟩)⟩
  let C : S := ⟨c, him (Or.inl rfl)⟩
  exact commutative U C (Subtype.ext hz) (fun a b => Subtype.ext (ha a b))
    (fun a => Subtype.ext (hs a)) (ht.subtype_mk _) (fun he => hne (congrArg Subtype.val he))

#print axioms spectral
end Separation
end Cyclic.Orders.Toral
end
