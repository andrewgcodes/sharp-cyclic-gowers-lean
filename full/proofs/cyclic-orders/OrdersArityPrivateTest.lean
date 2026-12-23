import OrdersArityCornerList

/-! After the sparse comparison one list of
bounded tests suffices. The index can depend arbitrarily
on the remaining steps, but not on the clock. The signed
pairing is over the full ambient product. -/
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


lemma private_score (f : ZMod p → ℂ) (A : I → X p r → ZMod p → ℂ)
    (a : X p r → I) (j : ℕ) (b : ZMod p) (c : X p r) :
    (𝔼 v, avg f v * conj (privateTest A a j b c v)).re =
      𝔼 u, cleanScore f (fun h => powered j (chooseAt A a h)) b u c := by
  rw [expect_cons,Complex.re_expect]
  simp only [private_test_cons,cleanScore]

set_option maxHeartbeats 1200000 in
theorem Selected.initial [Fintype I] (h : Selected d n F E ξ) (hf : Gowers.Glue.unit F)
    (A : I → X p (d+1) → ZMod p → ℂ) (ha : ∀ i v, Bdd (A i v))
    (a : X p (d+1) → I) {J : ℕ} (hJ : Fintype.card I ≤ 2^J)
    {w : X p (d+1) → ℂ} (hw : Bdd w)
    {B : Fin (d+1) → X p (d+1) → ZMod p → ℂ} (hb : omitFactors B)
    (hp : 2^(m+3) < p) (S : X p (d+1) × ZMod p → Prop) (hs : eps m ≤ Cube.pr S)
    (hc : ∀ v t, S (v,t) → E v ∧
      ‖decorated w (chooseAt A a) B v t - chi (ξ v) t‖ ≤ eps (m+4)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2^(m+3) ∧ ∃ b c,
      Fintype.card (Word (d+1) → I) ≤ 2^(J*2^(d+1)) ∧
      (∀ i, Bdd (cornerList A j b c i)) ∧
      eps ((n+(m+4)*2)*2^(d+1)) ≤
        (𝔼 v, avg (fun x => (F x:ℂ)) v * conj (privateTest A a j b c v)).re := by
  obtain ⟨j,hj,hj',b,c,hc'⟩ := h.sparse_remove hf (chooseAt A a)
    (fun v => ha (a v) v) hw hb hp S hs hc
  exact ⟨j,hj,hj',b,c,corner_count _ hJ,corner_bdd A ha j b c,
    hc'.trans_eq (private_score _ A a j b c).symm⟩

#print axioms private_score
#print axioms Selected.initial

end Cyclic.Orders.Joint.Arity
end
