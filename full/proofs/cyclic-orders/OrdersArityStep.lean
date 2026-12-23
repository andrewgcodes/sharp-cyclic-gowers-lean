import OrdersArityTransfer

/-! Pass from a real exterior observation to
the next complex prime inverse theorem. The diagonal and
the lower-order witness share one block with dimension
exponent d+1. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n m b C K : ℕ}


set_option maxHeartbeats 1600000 in
theorem Signal.prime (h : Signal d) (hprev : Prime (d+1)) : Prime (d+2) := by
  obtain ⟨C,hC,H⟩ := h
  intro A _
  let B := A+1
  have hB : 1 ≤ B := Nat.succ_pos _
  let j := copiesDiag (d+2)
  let F := j*(C*B^(d+1))+C*B+j+C*B*j
  have hF : 1 ≤ F := by
    have := Nat.mul_pos hC hB
    unfold F
    omega
  obtain ⟨D,hD,h₄⟩ := hprev F hF
  let M := D+F
  refine ⟨M+M+1,by omega,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := H (B*n) (hn.trans (Nat.le_mul_of_pos_left n hB))
  obtain ⟨R,hR⟩ := h₄ n hn
  refine ⟨max (d+3) (max P R),?_⟩
  intro p _ hp f hf hu
  obtain ⟨h5,hpr⟩ := max_le_iff.mp hp
  let T := fun g : ZMod p → ℂ => Block (d+2) ((M+M+1)*n^(d+1)) ((M+M+1)*n) g ∧ Bdd g
  have hr (u : ZMod p → ℝ) (hb : unit u)
      (hh : eps (A*n)/2 ≤ U (d+3) (fun x => (u x:ℂ))) :
      ∃ g, T g ∧ eps ((M+M+1)*n) ≤ corr (fun x => (u x:ℂ)) g := by
    have hδ : eps ((A+1)*n) ≤ eps (A*n)/2 := by
      rw [Nat.succ_mul,show eps (A*n)/2 = eps (A*n+1) by rw [eps,eps,pow_succ,div_div]]
      exact eps_le (by omega)
    obtain ⟨g,hg,hβ⟩ := hP (le_of_max_le_left hpr) hb (hδ.trans hh)
    have hub : Bdd (fun x => (u x:ℂ)) := fun x => by simpa using hb x
    obtain ⟨W,hW,hbW,hU⟩ := diagonal (by omega : 1 ≤ d+2) h5 hub hg hβ
    have he : C*(B*n)*j ≤ F*n := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
    obtain ⟨v,hv,hbv,hc⟩ := hR (le_of_max_le_right hpr) (bounded_mul hub hbW)
      ((eps_le he).trans hU)
    have hdM : D ≤ M := Nat.le_add_right ..
    have hfM : F ≤ M := Nat.le_add_left ..
    have ho : Block (d+2) (M*n^(d+1)) (M*n) W := by
      apply Block.mono hW
      · rw [mul_pow,← Nat.mul_assoc C,← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ((show j*(C*B^(d+1)) ≤ F by unfold F;omega).trans hfM)
      rw [← Nat.mul_assoc C]
      have h₀ : C*B+j ≤ M := (show C*B+j ≤ F by unfold F;omega).trans hfM
      apply le_trans _ (Nat.mul_le_mul_right n h₀)
      rw [Nat.add_mul]
      exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ (by omega))
    have hv' : Block (d+2) (M*n^(d+1)) (M*n) v :=
      Block.mono (Block.relax hv (by omega : d+1 ≤ d+2))
        (Nat.mul_le_mul hdM (Nat.pow_le_pow_right (by omega) (by omega)))
        (Nat.mul_le_mul_right _ hdM)
    refine ⟨_,⟨Block.mono (Block.mul ho hv' hbW hbv) ?_ ?_,bounded_mul hbW hbv⟩,?_⟩
    · rw [← Nat.add_mul];exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · rw [Nat.add_mul (M+M) 1,one_mul,Nat.add_mul M M];omega
    apply (eps_le (Nat.mul_le_mul_right _ (by omega : D ≤ M+M+1))).trans
    simpa only [corr,mul_assoc] using hc
  have hc (g : ZMod p → ℂ) (hg : T g) : T (fun x => conj (g x)) :=
    ⟨Block.conj hg.1,fun x => by rw [Complex.norm_conj]; exact hg.2 _⟩
  obtain ⟨g,⟨hg,hb⟩,he⟩ := real_reduction (d+3) hr hc hf hu
  exact ⟨g,hg,hb,he⟩

#print axioms Signal.prime

end Cyclic.Orders.Joint.Arity
end
