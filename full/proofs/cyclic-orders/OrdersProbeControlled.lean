import OrdersProbePool

/-! A single reference difference can be selected against all
bounded relation images in advance. The subsequent choice of the
relations themselves can depend on that difference. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n l : ℕ} [Fact (Nat.Prime p)] {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
open Menu (eval cost)
variable {a b d : ℕ}

def Testable (S : Finset (ZMod p →+ Space U W)) (b : ℕ)
    (P : ZMod p →+ Space U W) :=
  ∃ (J : Type) (_ : Fintype J) (v : J → ZMod p →+ Space U W) (w : J → ℤ),
    (∀ i, w i ≠ 0 → v i ∈ S) ∧ cost w ≤ 2^b ∧ eval v w = P

theorem test {S : Finset (ZMod p →+ Space U W)}
    (hs : Controlled S a b n d) (hD : 0 ≤ D) (l : ℕ) :
    ∃ T : Finset (ZMod p →+ Space U W), T.card ≤ 2^a ∧
    ∀ k, Valid T D l k → ∀ {X : Type} (Q : X → ZMod p →+ Space U W),
      (∀ x, Testable S b (Q x)) → (∀ x, Close (step U W) D (Q x k)) →
      Net U W (d*(D+D)) (d*(l+1)) Q := by
  obtain ⟨⟨T,ht,hT⟩,P,hp⟩ := hs
  refine ⟨T,ht,?_⟩
  intro k hk X Q hQ hc
  refine detected_net hD P T Q k ?_ ?_ hk.2 hc
  · intro x
    obtain ⟨J,_,v,w,hv,hw,he⟩ := hQ x
    rw [← he]
    exact box_linear (Menu.box_eval w v hw (fun j hj => hp _ (hv j hj)))
  intro x
  obtain ⟨J,_,v,w,hv,hw,he⟩ := hQ x
  rw [← he]
  exact hT _ _ hv hw

#print axioms test
end Cyclic.Orders.Joint.Probe
end
