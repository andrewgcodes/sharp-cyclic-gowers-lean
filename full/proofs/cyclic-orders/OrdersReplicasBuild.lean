import OrdersReplicasTest

/-! Select the successful tuples, then freeze a single
reference and the matching defect indices. Density and tag sizes
are independent of the bit count in the premise of the tests. -/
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


set_option maxHeartbeats 4900000 in
theorem build {p : I → H → Idx (Wide.tags n)} {P : I → Fin r → ℝ}
    (hP : Alone n f p P W) (hn : 1 ≤ n) (h₀ : l+1 ≤ m)
    (h₁ : l+1+Walks.side*n+3 ≤ A) (h₂ : l+1+(n+e)+5 ≤ A)
    {C : ℕ} (hf : Three.Family 9 A n (r+r+r) (d+D.r) (C*n^3)) :
    Nonempty (Result D l C) := by
  obtain ⟨c,hc⟩ := choose D
  obtain ⟨j,U,s,E,hj,hE,ht⟩ := Three.freeze_shifts (by decide) hf
    (show 1 ≤ 3*(1+n*9)+2*n by omega) (selected D c) hc (three P) (Fin.append W D.U)
  obtain ⟨z,hz,hg⟩ := fix_keys F hE s
  obtain ⟨a,ha⟩ := make_tag D hn p z s Prod.fst
  obtain ⟨b,hb⟩ := make_tag D hn p z s Prod.snd
  obtain ⟨g,hg'⟩ := make_tag D hn p z s (fun y => -(y.1+y.2))
  obtain ⟨hz',hs,_⟩ := ht z hz
  have hμ := (Drop.emono (show (2*9+3)*(3*(1+n*9)+2*n)+(n+(n+n))*9 ≤ 700*n by omega)).trans hg
  refine ⟨⟨_,hμ,fun x hx => (ht x hx.1).1.1,c,fun x hx => (ht x hx.1).1.2,a,b,g,j,hj,U,?_⟩⟩
  intro x hx i j' k hi hj' hk li lj lk ej ek
  exact run D hP h₀ h₁ h₂ hz' hs hx.2 (ht x hx.1).2.2 (ha _ i hi)
    (hb _ j' hj') (hg' _ k hk) li lj lk ej ek

#print axioms build
end Cyclic.Orders.Joint.Replicas
end
