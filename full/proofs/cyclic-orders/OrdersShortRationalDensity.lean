import OrdersShortCenter

/-! Density of the rational points of a rational subspace. This lets
closed commutator constraints be checked on rational points first. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset Module Cyclic.Sharp.Vertical
open scoped Classical commutatorElement
set_option autoImplicit false
variable {d R S : ℕ} {G : Model d} {D K W : Submodule ℚ (VecQ d)}

namespace Promotion

def points (K : Submodule ℚ (VecQ d)) : Submodule ℚ (Vec d) where
  carrier := realQ '' (K : Set (VecQ d))
  zero_mem' := ⟨0,K.zero_mem,realQ_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,K.add_mem hx hy,by ext i; simp [Cyclic.Sharp.Vertical.realQ]⟩
  smul_mem' := by
    rintro a _ ⟨x,hx,rfl⟩
    refine ⟨a • x,K.smul_mem a hx,?_⟩
    conv_rhs => rw [← Rat.cast_smul_eq_qsmul ℝ]
    ext i
    simp [Cyclic.Sharp.Vertical.realQ]

lemma closure_smul {x : Vec d} (hx : x ∈ (points K).topologicalClosure) (a : ℝ) :
    a • x ∈ (points K).topologicalClosure := by
  apply (Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun b => b • x ∈ (points K).topologicalClosure) a
  · exact (points K).isClosed_topologicalClosure.preimage
      (continuous_id.smul continuous_const)
  intro b
  rw [Rat.cast_smul_eq_qsmul]
  exact (points K).topologicalClosure.smul_mem b hx

theorem realSpace_closure (K : Submodule ℚ (VecQ d)) :
    (realSpace K : Set (Vec d)) = closure (realQ '' (K : Set (VecQ d))) := by
  refine Set.Subset.antisymm ?_ (closure_minimal (by
    rintro _ ⟨x,hx,rfl⟩
    exact realSpace_mem hx) (realSpace K).closed_of_finiteDimensional)
  intro x hx
  change x ∈ (points K).topologicalClosure
  induction hx using Submodule.span_induction with
  | mem _ h => exact subset_closure h
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h k => exact Submodule.add_mem _ h k
  | smul a _ _ h => exact closure_smul h a

lemma on_realSpace {Y : Type} [TopologicalSpace Y] {P : Set Y} (hp : IsClosed P)
    {f : Vec d → Y} (hf : Continuous f) (h : ∀ x ∈ K, f (realQ x) ∈ P)
    {x : Vec d} (hx : x ∈ realSpace K) : f x ∈ P := by
  change x ∈ (realSpace K : Set (Vec d)) at hx
  rw [realSpace_closure] at hx
  refine closure_minimal (t := f ⁻¹' P) ?_ (hp.preimage hf) hx
  rintro _ ⟨y,hy,rfl⟩
  exact h y hy

lemma on_realSpace₂ {Y : Type} [TopologicalSpace Y] {P : Set Y} (hp : IsClosed P)
    {f : Vec d → Vec d → Y} (hf : Continuous (Function.uncurry f))
    (h : ∀ x ∈ K, ∀ y ∈ W, f (realQ x) (realQ y) ∈ P)
    {x y : Vec d} (hx : x ∈ realSpace K) (hy : y ∈ realSpace W) : f x y ∈ P := by
  refine on_realSpace hp (f := fun x => f x y) (hf.comp (continuous_id.prodMk continuous_const)) ?_ hx
  intro u hu
  exact on_realSpace hp (f := f (realQ u)) (hf.comp (continuous_const.prodMk continuous_id)) (h u hu) hy

#print axioms realSpace_closure
#print axioms on_realSpace₂
end Promotion
end Cyclic.Orders.Nil
end
