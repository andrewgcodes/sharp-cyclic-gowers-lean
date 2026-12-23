import OrdersClockTestWitness

/-! Agreement in the one integer measurement implies
the original comparison hypotheses after a single scaling. No
choice of test is changed between pairs of words. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}

open NearFour.Three (Small)
open Menu (eval cost)

variable {N : ℕ}
open NearFour.Three (box_add box_sub)

open NearFour (Formal)
open NearFour.Three (Enforce)
open NearFour.Formal (eval_apply eval_map)
variable {X : Type} {q j : ℕ} {w : Formal (ZMod m)}



open Spread (Cycle)
variable {I : Type} [Fintype I] [AddCommGroup I]
    {g : I → ZMod m → ℝ} {F : Stack.Family n W e g} {K : ℕ}
    (D : Stack.Data n b W e g F K)

variable {D} (M : Witness D N) {i j : Formal (ZMod m)}

lemma Witness.short (hi : i.length ≤ 2^k) (h : k+N ≤ l) :
    (M.q • i).length ≤ 2^l := by
  rw [Formal.length_nsmul]
  apply (Nat.mul_le_mul M.hi hi).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Witness.matched (hv : i.Valid M.tag) (hw : j.Valid M.tag)
    (hi : i.length ≤ 2^k) (hj : j.length ≤ 2^k)
    (hh : i.eval M.z = j.eval M.z) (hk : k+2+N ≤ b) :
    Replicas.matchAt D (M.q • i) (M.q • j) := by
  have ht : (i-j).length ≤ 2^(k+1) := by
    rw [pow_succ,mul_two]
    exact (Formal.length_sub i j).trans (Nat.add_le_add hi hj)
  have hz : (i-j).eval M.z = 0 := by rw [Formal.eval_sub,hh,sub_self]
  have h₀ := M.test (i-j) (hv.sub hw) hz (k+1) ht
  intro v
  rw [← smul_sub]
  exact ⟨(h₀ v).1.mono hk,(h₀ v).2.mono hk⟩

theorem Witness.single (hi : i.length ≤ 2^k) (hk : k+1+N ≤ b)
    (hv : i.Valid M.tag) (hz : i.eval M.z = 0) (a : I) (ha : D.S a)
    (h : i.Valid (D.tag a)) :
    IBox n D.U (M.q • i.eval (g a)) := by
  have he := M.test i hv hz k hi
  have hp := D.test a ha (M.q • i) (h.nsmul _) (M.short hi (by omega))
    (fun v => ⟨(he v).1.mono hk,(he v).2.mono hk⟩)
  rwa [Formal.eval_nsmul] at hp

#print axioms Witness.matched
#print axioms Witness.single
end Cyclic.Orders.Joint.Digits
end
