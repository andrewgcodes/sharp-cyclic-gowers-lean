import OrdersDescentQuotient
import SharpLinkApprox

/-! Uniform approximation by a unit-bounded continuous function on a torus
quotient. The original group need not be metrizable. -/
noncomputable section
namespace Cyclic.Orders.Toral
open MeasureTheory Sharp Finset
open scoped Classical
set_option autoImplicit false
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]

namespace Dual

def finiteFactors (X : Type) [AddCommGroup X] [TopologicalSpace X] :
    StarSubalgebra ℂ C(X,ℂ) where
  carrier := {f | ∃ S : Finset (chars X), ∀ x y, (∀ χ ∈ S, χ x = χ y) → f x = f y}
  algebraMap_mem' := fun _ => ⟨∅, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨S,hS⟩ ⟨T,hT⟩
    exact ⟨S ∪ T, fun x y h => congrArg₂ (· + ·)
      (hS x y fun χ hχ => h χ (mem_union_left _ hχ))
      (hT x y fun χ hχ => h χ (mem_union_right _ hχ))⟩
  mul_mem' := by
    rintro f g ⟨S,hS⟩ ⟨T,hT⟩
    exact ⟨S ∪ T, fun x y h => congrArg₂ (· * ·)
      (hS x y fun χ hχ => h χ (mem_union_left _ hχ))
      (hT x y fun χ hχ => h χ (mem_union_right _ hχ))⟩
  star_mem' := by
    rintro f ⟨S,hS⟩
    exact ⟨S, fun x y h => congrArg star (hS x y h)⟩

variable [IsTopologicalAddGroup X] [T2Space X]

theorem dense : (finiteFactors X).topologicalClosure = ⊤ := by
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y hxy
  obtain ⟨χ, hχ⟩ := chars_separate hxy
  let f : C(X,ℂ) := ⟨charValue χ, charValue_cont _⟩
  have hf : f ∈ finiteFactors X := by
    refine ⟨{χ}, fun a b h => ?_⟩
    change ((χ a).toCircle : ℂ) = ((χ b).toCircle : ℂ)
    rw [h _ (mem_singleton_self _)]
  exact ⟨_, ⟨f,hf,rfl⟩, fun he => hχ (charValue_inj he)⟩

omit [T2Space X] in
theorem factor [ConnectedSpace X] {g : C(X,ℂ)} (hg : g ∈ finiteFactors X) :
    ∃ d, ∃ π : X →ₜ+ Torus d, Function.Surjective π ∧
      ∃ F : Torus d → ℂ, Continuous F ∧ ∀ x, F (π x) = g x := by
  obtain ⟨S,hS⟩ := hg
  obtain ⟨d,a,ha,hh⟩ := basis S
  let π := evalMap a
  have hs : Function.Surjective π := eval_surj ha
  have hc : Continuous π := π.continuous
  let F : Torus d → ℂ := fun y => g (Function.surjInv hs y)
  have he (x : X) : F (π x) = g x := hS _ _ (hh _ _ (Function.surjInv_eq hs (π x)))
  refine ⟨d, π, hs, F, ?_, he⟩
  apply (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.mpr
  exact (show F ∘ π = g from funext he).symm ▸ g.continuous

end Dual

theorem torus_approx [IsTopologicalAddGroup X] [T2Space X] [ConnectedSpace X]
    (f : X → ℂ) (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d, ∃ π : X →ₜ+ Torus d, Function.Surjective π ∧ ∃ F : Torus d → ℂ,
      Continuous F ∧ (∀ y, ‖F y‖ ≤ 1) ∧ ∀ x, ‖f x - F (π x)‖ ≤ ε := by
  let f' : C(X,ℂ) := ⟨f,hf⟩
  have hh : f' ∈ closure (Dual.finiteFactors X : Set C(X,ℂ)) := by
    change f' ∈ (Dual.finiteFactors X).topologicalClosure
    rw [Dual.dense]
    trivial
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp hh ε hε
  obtain ⟨d,π,hπ,F,hF,he⟩ := Dual.factor hg
  refine ⟨d, π, hπ, Coord.clip ∘ F, Assembly.clip_continuous.comp hF,
    fun _ => Coord.norm_clip _, fun x => ?_⟩
  rw [Function.comp_apply, he]
  have hc := Coord.clip_contract (f x) (g x)
  rw [Coord.clip_eq (hb x)] at hc
  rw [dist_eq_norm] at hdist
  exact hc.trans (((f'-g).norm_coe_le_norm x).trans hdist.le)

#print axioms torus_approx
end Cyclic.Orders.Toral
end
