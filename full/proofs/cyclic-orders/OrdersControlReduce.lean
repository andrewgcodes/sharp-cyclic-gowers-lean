import OrdersControlReductionStep
import OrdersCoordPeriod

/-!
# Resonant descent for arbitrary finite step

The new model, its continuous filtered lattice homomorphism, and the
prime threshold depend only on the test. The threshold excludes the
prime divisors of the fixed content multiplier. The sum of the weights
strictly decreases and the declared step is preserved.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
set_option autoImplicit false
variable {d : ℕ} {G : Model d}

theorem Test.reduce_hom (L : Test G) :
    ∃ (e : ℕ) (H : Model e) (π : H.Hom G) (P : ℕ),
      H.step = G.step ∧ cost H < cost G ∧ Continuous π.toFun ∧
        ∀ p [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p, L.hit g.path →
          ∃ g' : Cycle H p, ∀ n : ℤ, G.EquivMod (g.path n) (π.toFun (g'.path n)) := by
  obtain ⟨A⟩ := L.adapted
  have h : ReducedLaw A.frame.model A.i := by
    change Cross G.w (G.w A.i - 1) (fun x y => A.frame.op x y A.i - (x A.i + y A.i))
    rw [A.weight]
    exact A.cross_of_reduced L.reduced
  obtain ⟨e,H,π,hs,hd,hc,hr⟩ := A.descend h
  refine ⟨e,H,π,A.c.natAbs+1,hs,hd,hc,?_⟩
  intro p _ hp hlt g
  exact hr p hp hlt g (h.test.period_value (A.frame.changeCycle g))

theorem reduction : Reduction := fun L => L.reduce_hom

#print axioms Test.reduce_hom
#print axioms reduction
end Cyclic.Orders.Nil.Balance
