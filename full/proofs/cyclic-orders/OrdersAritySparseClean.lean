import OrdersArityPowerFaces

/-! Sparse agreement up to arbitrary proper factors
gives one endpoint and one rectangle for a single rescaled
power of the original dictionary. Both the sparse mark
and those factors have disappeared from the conclusion. -/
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
variable {j : ℕ} {B : Fin r → X p r → ZMod p → ℂ} {w : X p r → ℂ}


set_option maxHeartbeats 1400000 in
theorem Selected.sparse_remove (h : Selected d n F E ξ) (hf : Gowers.Glue.unit F)
    (V : X p (d+1) → ZMod p → ℂ) (hv : ∀ v, Bdd (V v))
    {w : X p (d+1) → ℂ} (hw : Bdd w)
    {B : Fin (d+1) → X p (d+1) → ZMod p → ℂ} (hb : omitFactors B)
    (hp : 2^(m+3) < p) (S : X p (d+1) × ZMod p → Prop) (hs : eps m ≤ Cube.pr S)
    (hc : ∀ v t, S (v,t) → E v ∧ ‖decorated w V B v t - chi (ξ v) t‖ ≤ eps (m+4)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2^(m+3) ∧ ∃ b c, eps ((n+(m+4)*2)*2^(d+1)) ≤
      𝔼 u, cleanScore (fun x => (F x:ℂ)) (fun v => powered j (V v)) b u c := by
  obtain ⟨j,hj,hj',hm⟩ := h.dyadic_gain _ (decorated_bdd V hv hw hb) hp S hs hc
  have hF : Bdd (fun x => (F x:ℂ)) := fun x => by simpa using hf x
  refine ⟨j,hj,hj',?_⟩
  rw [eps_pow]
  refine remove_factors hF _ (raise_omit hb j) (eps_pos _).le (hm.trans ?_)
  unfold directMass
  refine expect_le_expect fun v _ => ?_
  change sharedMass _ (powered j (decorated w V B v)) ≤ _
  rw [decorated_power]
  exact contract_mass _ _ (z:=w v^j) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw v))

#print axioms Selected.sparse_remove

end Cyclic.Orders.Joint.Arity
end
