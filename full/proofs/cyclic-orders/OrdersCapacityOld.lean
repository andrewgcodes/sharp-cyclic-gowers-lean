import OrdersCapacityFine
import OrdersOrderedNearFour

/-! Append all old coarse digits as a block of integral
ordinary lifts. Their joint defect is obtained from a single
defect of the underlying lift. -/
noncomputable section
namespace Cyclic.Orders.Joint.Capacity
open Finset
open NearFour (Vec Lifts)
open NearFour.ShortGrid (Coeff graph)
open Menu (eval cost)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I : Type} [Fintype I] {p r n H K C : ℕ} [NeZero p]
  {Z : ZMod p → Vec r}

variable (A : Chart.Data n K C Z)

def digits (x : ZMod p) : Vec r := fun i => A.coarse x i

theorem digits_linear (x : ZMod p) :
    digits A x = (A.dual-NearFour.ShortGrid.mask A.axis C A.dual) (Z x) :=
  funext fun i => A.parts.long x i

theorem digits_lifts (hz : Lifts n Z) {l : ℕ} (hn : n ≤ l) (hc : C^9 ≤ 2^l) :
    Lifts l (digits A) := by
  refine ⟨hz.size.trans hn,?_,?_,?_⟩
  · intro x i
    unfold digits Chart.Data.coarse
    exact_mod_cast (A.parts.large x i).trans (by exact_mod_cast hc : ((C^9:ℕ):ℤ) ≤ 2^l)
  · intro i
    exact ⟨0,fun x => ⟨A.coarse x i,by simp [digits]⟩⟩
  · intro h
    let L := A.dual-NearFour.ShortGrid.mask A.axis C A.dual
    have he (z : ZMod p × ZMod p) : NearFour.defect (digits A) z = L (NearFour.defect Z z) := by
      simp only [L,NearFour.defect,digits_linear,map_sub,map_add]
    exact (NearFour.ShortGrid.post_card _ _ L he).trans ((hz.mono hn).regular)

theorem inherit_tag {s n' K' C' : ℕ} {X : ZMod p → Vec s} (B : Chart.Data n' K' C' X)
    (hb : 2 ≤ C') (f : Fin r → Fin s) (hf : ∀ x i, X x (f i) = digits A x i)
    {x y} (he : B.coarse x = B.coarse y) : A.coarse x = A.coarse y := by
  funext i
  apply Int.cast_injective (α:=ℝ)
  change digits A x i = digits A y i
  rw [← hf,← hf]
  exact keep_integer B (fun z => ⟨_,hf z i⟩) hb he

#print axioms digits_lifts
#print axioms inherit_tag
end Cyclic.Orders.Joint.Capacity
end
