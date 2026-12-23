import OrdersCrossingRaw

/-! The comparison can be supplied on the graph chosen
from the actual norm input. The only observation hypothesis
is on the public dictionary at the raw vertex arguments. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
open Sharp (eps)
variable {p r m J : ℕ}
open Cyclic.Orders.Flag (X avg)
variable [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
open Arity
open Cyclic.Orders.Flag (Word)
variable {d n : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}
variable {A C : ℕ} {I : Type} {V : I → X p (d+1) → ZMod p → ℂ}


theorem supplies_of_vertices {b t₀ : ℕ} (hb : 3 ≤ b)
    (h : ∀ t : ℕ, 2 ≤ t → t₀ ≤ t → ∃ P : ℕ,
      ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p →
      ∀ {F : ZMod p → ℝ} {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p},
        Gowers.Glue.unit F → eps (t^b) ≤ Gowers.U (d+3) (fun x => (F x:ℂ)) →
        Selected d (Spectrum.cost d*t^b) F E ξ →
        ∃ (I : Type) (inst : Fintype I) (V : I → X p (d+1) → ZMod p → ℂ),
          @Fintype.card I inst ≤ 2^(A*(t^b)^2) ∧ Nonempty (Comparison d A (t^b) E ξ V) ∧
            OnVertices d A C (t^b) V) :
    Supplies d := by
  refine ⟨b,hb,A,C+d+A+5,t₀,?_⟩
  intro t ht h₀
  obtain ⟨P,hP⟩ := h t ht h₀
  refine ⟨P,?_⟩
  intro p _ hp F E ξ hf hu hs
  obtain ⟨I,inst,V,hc,⟨hV⟩,hv⟩ := hP hp hf hu hs
  let _ : Fintype I := inst
  exact hV.offer (Nat.one_le_pow _ _ (by omega)) hc hv

#print axioms supplies_of_vertices

end Cyclic.Orders.Joint.Crossing
end
