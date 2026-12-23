import OrdersRelayCyclic

/-! The new columns are a linear list of vectors.
Their entries can be read on a scalar list of length linear in the
number of rows times the bit budget. The older list is kept separate. -/
noncomputable section
namespace Cyclic.Orders.Joint.Relay
open Finset
open Denom.Exact (IBox ev)
open NearFour (Vec Regular)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Three (Small)
open Menu (eval)
open Walks (Palette)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n b d e r l m k t : ℕ} [NeZero m] {W : Vec d}


open Wide (Pair)
open Ordered (Idx)

def JointRead (n : ℕ) (W : Vec d) (f : ZMod m → Vec r) :=
  ∃ (q k : ℕ) (z : ZMod m → Fin k → ℤ) (P : Fin k → Vec r)
    (g : Idx n → Vec r) (u : ZMod m → Idx n),
    1 ≤ q ∧ q ≤ 2^n ∧ Digits.Tuple n z ∧
    ∀ x i, IBox n W ((q • f x - (g (u x) + eval P (z x))) i)

theorem joint {f : ZMod m → Vec r} (h : Description n W f) : JointRead n W f := by
  obtain ⟨q,k,z,P,T,hq,hb,hz,hT,he⟩ := h
  obtain ⟨u,hu⟩ := NearFour.PairProof.encode T hT
  let g := T ∘ Function.invFun u
  refine ⟨q,k,z,P,g,u,hq,hb,hz,?_⟩
  intro x i
  have hh : g (u x) = T x := hu _ _ (Function.invFun_eq (Set.mem_range_self x))
  rw [hh]
  exact he x i

theorem separate {f : ZMod m → Vec r} (h : Description n W f) :
    ∃ (q : ℕ) (g : Idx n → Vec r) (u : ZMod m → Idx n) (P : Vec (n*r)),
      1 ≤ q ∧ q ≤ 2^n ∧ ∀ x i, Pair P W n n ((q • f x - g (u x)) i) := by
  obtain ⟨q,k,z,P,g,u,hq,hb,hz,he⟩ := joint h
  have hk : Fintype.card (Fin k × Fin r) ≤ n*r := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_le_mul_right r hz.1
  obtain ⟨A,hA⟩ := NearFour.Three.box_pad hk (Stencil.flat P)
  refine ⟨q,g,u,A,hq,hb,?_⟩
  intro x i
  have hv : IBox n P (eval P (z x)) := ⟨_,hz.2.1 x,rfl⟩
  refine ⟨_,_,hA _ _ (Stencil.flatten hv i),he x i,?_⟩
  simp only [Pi.add_apply,Pi.sub_apply]
  abel

#print axioms joint
#print axioms separate
end Cyclic.Orders.Joint.Relay
end
