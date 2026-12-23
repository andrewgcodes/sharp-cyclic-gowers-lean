import OrdersMeetAxes

/-! All coefficient and splitting costs are fixed before
the tested word length. The anchor count and the logarithm of each
axis length are at most the final bit budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Meet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]



def Prepare (A C : ℕ) :=
  ∀ {n p r : ℕ} [NeZero p], 2 ≤ n →
  ∀ {T : ZMod p → Fin r → ℤ}, Digits.Tuple (A*n) T →
  ∀ {S : Finset (Fin r → ℤ)}, S ⊆ Cube.values T → (Cube.values T).card ≤ 2^(A*n)*S.card →
    ∃ B : AxisFamily (C*n) (lift T), Bounded _ B ∧ Supports T S (A*n) B

theorem prepare (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, A ≤ C ∧ Prepare A C := by
  obtain ⟨K,_,h⟩ := anchors A ha
  refine ⟨K+1+(K+A),by omega,?_⟩
  intro n p r _ hn T ht S hS hs
  obtain ⟨s,D,u,z,w,hr,hD,hd,hu,hz,hreg,hw,he⟩ := h n hn ht.1 T ht.2.1 ht.2.2 S hS hs
  exact axes hD hd ⟨hr,hz,hreg⟩ hu hw he (by simp only [add_mul,one_mul];omega)

#print axioms prepare
end Cyclic.Orders.Joint.Meet
end
