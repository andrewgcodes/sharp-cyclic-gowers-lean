import OrdersAritySigned

/-! Turn the sparse clock comparison into a single
positive spectral gain at the original tuple arity. After
this step the support mask can be discarded. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n b p : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℝ}
    {E : X p (d+1) → Prop} {ξ : X p (d+1) → ZMod p}
variable {I : Type} [Fintype I] {m a : ℕ}


theorem Selected.sparse_gain (h : Selected d n f E ξ)
    (V : X p (d+1) → ZMod p → ℂ) (hv : ∀ v, Bdd (V v))
    {N : ℕ} {ρ : ℝ} (hn : 0 < N) (hp : N < p) (hρ : 0 < ρ)
    (hlen : 8 ≤ ρ*N) (S : X p (d+1) × ZMod p → Prop) (hs : ρ ≤ Cube.pr S)
    (hc : ∀ v t, S (v,t) → E v ∧ (N:ℝ)*‖V v t - chi (ξ v) t‖ ≤ 1/2) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ eps n * (ρ/16)^2 ≤
      directMass (fun x => (f x:ℂ)) (fun v => powered j (V v)) := by
  obtain ⟨j,hj,hj',he⟩ := sparse_atom E ξ V hv hn hp hρ hlen S hs hc
  refine ⟨j,hj,hj',h.signed _ (fun _ => 1) (fun _ => norm_one.le) (by positivity) ?_⟩
  simpa only [one_mul] using he

theorem Selected.dyadic_gain (h : Selected d n f E ξ)
    (V : X p (d+1) → ZMod p → ℂ) (hv : ∀ v, Bdd (V v))
    (hp : 2^(m+3) < p) (S : X p (d+1) × ZMod p → Prop) (hs : eps m ≤ Cube.pr S)
    (hc : ∀ v t, S (v,t) → E v ∧ ‖V v t - chi (ξ v) t‖ ≤ eps (m+4)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2^(m+3) ∧ eps (n+(m+4)*2) ≤
      directMass (fun x => (f x:ℂ)) (fun v => powered j (V v)) := by
  have hlen : 8 ≤ eps m * ((2^(m+3):ℕ):ℝ) := by
    rw [eps,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    field_simp
    norm_num
  have hsmall : ((2^(m+3):ℕ):ℝ)*eps (m+4) = 1/2 := by
    rw [eps,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) (m+3)]
    field_simp
  rw [Ordered.eps_add',eps_pow,show eps (m+4) = eps m/16 by rw [eps,eps,pow_add,div_div];norm_num]
  refine h.sparse_gain V hv (by positivity) hp (eps_pos _) hlen S hs ?_
  intro v t ht
  obtain ⟨he,hv'⟩ := hc v t ht
  exact ⟨he,(mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg _)).trans_eq hsmall⟩

#print axioms Selected.sparse_gain
#print axioms Selected.dyadic_gain

end Cyclic.Orders.Joint.Arity
end
