import OrdersPolarAngleProduct

/-! Keep every contribution of an unsplit integer
word. Each translate has its own third discrepancy, without
any agreement hypothesis between distinct triples. -/
noncomputable section
namespace Cyclic.Orders.Joint.Polarize
open Finset Gowers Cyclic.Orders.Flag Cyclic.Orders.Flag.Diag
open NearFour (Vec)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r m : ℕ}
open Response (MeasuredGraph toSteps)
open Response.Refine (left right shadow)
open NearFour (Freiman)
variable [Fact (Nat.Prime p)] [Tall.Scale] {A B C L t : ℕ} {f : ZMod p → ℝ}
    (G : MeasuredGraph f A B C L t) (s : Fin 3)
    {h : X p 3} {w : Word 3} {i k : Fin 3}
variable (M : Vec G.S.d →ₗ[ℝ] ℝ)
variable (z : ZMod p → ZMod p → ℤ)


def sample (j : Fin (copiesDiag 3)) (x : ZMod p) :=
  z (G.u (left s)+(G.v j + commonSlope 3*x))
    (G.u (right s)+(G.v j + commonSlope 3*x))

def integerAt (h : X p 3) (j : Fin (copiesDiag 3)) (w : Word 3) :=
  z (pointOn G h j w (left s)) (pointOn G h j w (right s))

def discrepancy (h : X p 3) (j : Fin (copiesDiag 3)) : ℤ :=
  let u := integerAt G s z h j
  u {0,1,2} - u {0,1} - u {0,2} - u {1,2} + u {0} + u {1} + u {2} - u ∅

def kappa (x y : ZMod p) (j : Fin (copiesDiag 3)) :=
  sample G s z j (x+y) - sample G s z j x - sample G s z j y + sample G s z j 0

lemma kappa_symm (x y : ZMod p) (j : Fin (copiesDiag 3)) :
    kappa G s z x y j = kappa G s z y x j := by
  unfold kappa
  rw [add_comm x y]
  ring

lemma discrepancy_real (h : X p 3) (j : Fin (copiesDiag 3)) :
    third (fun w => (integerAt G s z h j w:ℝ)) = (discrepancy G s z h j:ℝ) := by
  simp only [third,discrepancy,Int.cast_add,Int.cast_sub]

lemma kappa_real (h : X p 3) (j : Fin (copiesDiag 3)) (he : i ≠ k) :
    rect (fun w => (integerAt G s z h j w:ℝ)) ∅ i k = (kappa G s z (h i) (h k) j:ℝ) := by
  have hn : i ∉ insert k (∅ : Word 3) := by simp [he]
  simp only [integerAt,rect,kappa,sample,pointOn,node,vertex,sum_insert hn,
    sum_insert (notMem_empty _),sum_empty,mul_add,mul_zero,add_zero,Int.cast_add,Int.cast_sub]

#print axioms kappa_symm
#print axioms discrepancy_real
#print axioms kappa_real

end Cyclic.Orders.Joint.Polarize
end
