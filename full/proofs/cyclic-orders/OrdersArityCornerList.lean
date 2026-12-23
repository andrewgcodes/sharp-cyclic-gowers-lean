import OrdersAritySparseClean

/-! The private choice at the original vertices
becomes one tuple of indices. This tuple is independent of
the distinguished clock variable. All functions in the new
list are formed before choosing the indices. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Cyclic.Orders.Flag (X avg der corner Word)
open Cyclic.Orders.Flag.Removal (phaseDiff)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
variable {d : ℕ} {η : ℝ}
variable {n m : ℕ} {F : ZMod p → ℝ} {E : X p (d+1) → Prop}
    {ξ : X p (d+1) → ZMod p}
open Cyclic.Orders.Flag.Removal (masked)
variable {I : Type}


def chooseAt (A : I → X p r → ZMod p → ℂ) (a : X p r → I) (h : X p r) := A (a h) h

def cornerIndex (a : X p r → I) (c h : X p r) (w : Word r) :=
  a (masked c h w)

def cornerList (A : I → X p r → ZMod p → ℂ) (j : ℕ) (b : ZMod p) (c : X p r)
    (i : Word r → I) (v : X p (r+1)) :=
  conj (∏ w : Word r, twist (r-w.card)
    (paired (powered j (A (i w) (masked c (Fin.tail v) w))) (b+v 0) b))

def privateTest (A : I → X p r → ZMod p → ℂ) (a : X p r → I)
    (j : ℕ) (b : ZMod p) (c : X p r) (v : X p (r+1)) :=
  cornerList A j b c (cornerIndex a c (Fin.tail v)) v

lemma corner_count [Fintype I] (r : ℕ) (hc : Fintype.card I ≤ 2^n) :
    Fintype.card (Word r → I) ≤ 2^(n*2^r) := by
  simp only [Fintype.card_fun,Word,Fintype.card_finset,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left hc _

lemma corner_bdd (A : I → X p r → ZMod p → ℂ)
    (ha : ∀ i h, Bdd (A i h)) (j : ℕ) (b : ZMod p) (c : X p r) (i : Word r → I) :
    Bdd (cornerList A j b c i) := by
  intro v
  rw [cornerList,Complex.norm_conj,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) fun w _ => ?_
  rw [norm_twist,paired,norm_mul,Complex.norm_conj,powered,powered,norm_pow,norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (ha _ _ _)) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (ha _ _ _))

lemma private_test_cons (A : I → X p r → ZMod p → ℂ) (a : X p r → I)
    (j : ℕ) (b u : ZMod p) (c h : X p r) :
    conj (privateTest A a j b c (Fin.cons u h)) =
      phaseDiff (endpoint (fun v => powered j (chooseAt A a v)) b u) c h := by
  simp only [privateTest,cornerList,Fin.tail_cons,Fin.cons_zero,Complex.conj_conj,
    phaseDiff,cornerIndex,endpoint,chooseAt]

#print axioms corner_count
#print axioms corner_bdd
#print axioms private_test_cons

end Cyclic.Orders.Joint.Arity
end
