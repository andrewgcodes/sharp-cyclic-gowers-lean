import OrdersResponseDefs

noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Gowers.Glue
variable {p n : ℕ}

def toSteps (p : ℕ) : Point (ZMod p) ≃ X p 3 where
  toFun v := ![v.1,v.2.1,v.2.2]
  invFun v := (v 0,v 1,v 2)
  left_inv _ := rfl
  right_inv _ := by funext i;fin_cases i <;> rfl

lemma axis₀ (a b c : ZMod p) : axis (0:Fin 3) ![b,c] a = ![a,b,c] := by
  funext i;fin_cases i <;> rfl

lemma axis₁ (a b c : ZMod p) : axis (1:Fin 3) ![a,c] b = ![a,b,c] := by
  funext i;fin_cases i <;> rfl

lemma axis₂ (a b c : ZMod p) : axis (2:Fin 3) ![a,b] c = ![a,b,c] := by
  funext i;fin_cases i <;> rfl

theorem source [NeZero p] {E : X p 3 → Prop} {ξ : X p 3 → ZMod p} {f : ZMod p → ℝ}
    (h : Triple n f E ξ) :
    eps n ≤ Cube.pr (E ∘ toSteps p) ∧
      Separate3 (E ∘ toSteps p) (fun z => ((ξ (toSteps p z)).val:ℝ)/p) := by
  refine ⟨h.popular.trans_eq (Ordered.pr_bij (toSteps p) E).symm,?_,?_,?_⟩
  · intro b c
    simpa only [axis₀] using! h.lines 0 ![b,c]
  · intro a c
    simpa only [axis₁] using! h.lines 1 ![a,c]
  · intro a b
    simpa only [axis₂] using! h.lines 2 ![a,b]

#print axioms source
end Cyclic.Orders.Joint.Response
end
