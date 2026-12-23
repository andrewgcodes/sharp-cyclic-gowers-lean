import OrdersBracketExactFourReadout
import OrdersOrderedNearFour

/-! Rechart local integral differences on the two original projections.
The final character enlargements are chosen before the tests and the
same integer multiplier, polynomial on the visible scale, serves every
test. No further restriction of the real agreement set is used. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r s d m n A B C t : ℕ}

open Rechart

theorem rechart : Rechart := by
  intro A hA
  obtain ⟨B,hB,henlarge⟩ := enlarge A hA
  let C := (A+9*B)*7
  have hC : 6*B ≤ C := by unfold C; omega
  refine ⟨C,by omega,?_⟩
  intro t ht
  obtain ⟨R,hR⟩ := henlarge (t^8) (ht.trans (Nat.le_self_pow (by decide) _))
  refine ⟨R,?_⟩
  intro p _ hp r s d S Z Y f hd hS hZ hY hf hready
  have hproj := projected hS
  obtain ⟨r',Z',hZ',hπ,⟨X⟩⟩ := hR hp hZ hproj.1 (A*t^9)
  obtain ⟨s',Y',hY',hρ,⟨W⟩⟩ := hR hp hY hproj.2 (A*t^9)
  have hscale : B*t^8 ≤ C*t^8 := Nat.mul_le_mul_right _ (by omega)
  refine ⟨r',s',Z',Y',hZ'.mono hscale,hY'.mono hscale,hπ,hρ,?_⟩
  obtain ⟨T,hcard,hshort,hterms⟩ := hready
  refine ⟨X.q * W.q,T,Nat.mul_pos X.lower W.lower,?_,?_,hshort,?_⟩
  · refine (multiplier X W).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hC
  · exact hcard.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega))))
  have hterm : (A*t^9+9*(B*t^8))*7 ≤ C*t^9 := by
    calc
      _ ≤ (A*t^9+9*(B*t^9))*7 := by
        have hpow : t^8 ≤ t^9 := Nat.pow_le_pow_right (by omega) (by decide)
        gcongr
      _ = C*t^9 := by unfold C; ring
  have h₁ : t^9 ≤ A*t^9 := Nat.le_mul_of_pos_left _ hA
  have hn : 1 ≤ B*t^8 := Nat.mul_pos (by omega) (by positivity)
  intro v hv
  obtain ⟨F,L,hF,hL⟩ := hterms v hv
  obtain ⟨P,hP⟩ := test_row hn X W hπ hρ hZ'.size hY'.size hd hf v
    (fun i => (hshort v hv i).trans (Nat.pow_le_pow_right (by decide) (by omega))) hF hL
  refine ⟨P,fun a x h => ?_⟩
  obtain ⟨z,hz,he⟩ := hP a x h
  exact ⟨z,hz.trans (Nat.pow_le_pow_right (by decide) hterm),he⟩

#print Rechart
#print axioms rechart
end Cyclic.Orders.NearFour.Exact
end
