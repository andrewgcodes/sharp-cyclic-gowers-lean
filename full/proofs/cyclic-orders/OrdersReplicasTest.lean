import OrdersReplicasResult

/-! Apply the frozen intersection after rewriting the
live expression by each of the nine zero-sum shifts. -/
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


def Good (D : Data n m W e f F K) (q : I → H → Idx (Wide.tags n)) (z : Trio I)
    (s : Fin 9 → I × I) (a : I) (r : I × I → I) (w : Formal H) :=
  w.Valid (D.tag a) ∧ ∀ i, live F q a (r (s i)) w ∧ Shared D z (s i) w

set_option maxHeartbeats 4500000 in
theorem run {p : I → H → Idx (Wide.tags n)} {P : I → Fin r → ℝ}
    (hP : Alone n f p P W) (h₀ : l+1 ≤ m)
    (h₁ : l+1+Walks.side*n+3 ≤ A) (h₂ : l+1+(n+e)+5 ≤ A)
    {z x : Trio I} {s : Fin 9 → I × I} {c : Colour n}
    (hz : selected D c z) (hs : ∀ a, selected D c (move z (s a)))
    (hc : ∀ a, key F (s a) x = key F (s a) z)
    {d' : ℕ} {U : Fin d' → ℝ}
    (hU : Three.Pass A n (three P) (Fin.append W D.U) U (fun a => move x (s a)))
    {i j k : Formal H}
    (hi : Good D p z s x.1 Prod.fst i) (hj : Good D p z s x.2.1 Prod.snd j)
    (hk : Good D p z s x.2.2 (fun y => -(y.1+y.2)) k)
    (li : i.length ≤ 2^l) (lj : j.length ≤ 2^l) (lk : k.length ≤ 2^l)
    (ej : matchAt D j i) (ek : matchAt D k i) : IBox n U (pay x i j k f) := by
  apply hU
  intro a
  obtain ⟨⟨hi₁,hi₂⟩,vi⟩ := hi.2 a
  obtain ⟨⟨hj₁,hj₂⟩,vj⟩ := hj.2 a
  obtain ⟨⟨hk₁,hk₂⟩,vk⟩ := hk.2 a
  have hh := compare D h₀ hz (hs a) (hc a) ⟨hi₁,vi⟩ ⟨hj₁,vj⟩ ⟨hk₁,vk⟩ li lj lk ej ek
  have hv := pay_three (x:=move x (s a)) hP hi₂ hj₂ hk₂ li lj lk
  exact cover hv hh (by omega) h₁ h₂

#print axioms run
end Cyclic.Orders.Joint.Replicas
end
