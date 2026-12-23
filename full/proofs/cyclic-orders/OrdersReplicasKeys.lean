import OrdersReplicasSample

/-! Freeze the individual shift indices only after
selecting the successful intersection. All reference points are
drawn from the retained event. -/
noncomputable section
namespace Cyclic.Orders.Joint.Replicas
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}

open Cyclic.Orders.NearFour
open Cyclic.Orders.Joint.Stack (Family Data Mark)
open Drop (Trio total move)
variable [AddCommGroup H]
  {f : I → H → ℝ} {F : Family n W e f} {K : ℕ}
  (D : Data n m W e f F K)


omit [Fintype H] in
theorem fix_keys {E : Trio I → Prop} (F : Family n W e f) (hE : eps k ≤ pr E)
    (s : Fin 9 → I × I) :
    ∃ z : Trio I, E z ∧ eps (k+(n+(n+n))*9) ≤
      pr (fun x => E x ∧ ∀ i, key F (s i) x = key F (s i) z) := by
  let q (x : Trio I) := fun i => key F (s i) x
  have hi : Fintype.card (Fin 9 → Idx n × Idx n × Idx n) ≤ 2^((n+(n+n))*9) := by
    simp only [Idx,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,pow_mul,pow_add,le_rfl]
  obtain ⟨v,hv⟩ := Drop.freeze E q hi hE
  obtain ⟨z,hz,hq⟩ := Cube.pr_exists ((Drop.epos _).trans_le hv)
  exact ⟨z,hz,hv.trans (Cube.pr_mono fun x hx =>
    ⟨hx.1,fun i => congrFun (hx.2.trans hq.symm) i⟩)⟩

#print axioms fix_keys
end Cyclic.Orders.Joint.Replicas
end
