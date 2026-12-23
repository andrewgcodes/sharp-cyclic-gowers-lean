import OrdersPilotFreeze
import OrdersPool

/-! At the frozen pilot a common box contains the intersection
for every surviving anchor. The entropy estimate is retained for
the very same collection of clocks. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pilot
open Finset Counting
open Cube (pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [Fintype H] [Fintype X] [Nonempty X]
  {n k : ℕ}

open Denom.Exact (IBox)
variable {G : Type} [AddCommGroup G] {d a c l : ℕ}

structure PoolData (d l c a : ℕ) (P : H → Fin d → G) where
  S : Finset G
  T : Finset G
  m : ℕ
  U : Fin m → G

namespace PoolData

variable {P : H → Fin d → G} (A : PoolData d l c a P)

def SmallSet :=
  (A.T.card:ℝ) ≤ Real.exp (↑c:ℝ) ∧
  (∀ x, Pool.Inside A.S (2^a) x → x ∈ A.T) ∧
  (∀ x ∈ A.S, IBox l A.U x)

def captures (v : Fin k → H) :=
  ∀ g, (∀ i, IBox a (P (v i)) g) → g ∈ A.S

end PoolData


set_option maxHeartbeats 900000 in
theorem select (b : ℕ) (hb : 1 ≤ b) (A : ℕ) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {G H X : Type} [AddCommGroup G] [AddCommGroup H]
      [Fintype H] [Fintype X] [Nonempty X] {d n : ℕ},
      (2^(t^b))^2 < p → (∀ g : G, p • g = 0) → d ≤ A*t^b →
    ∀ (P : H → Fin d → G) (D : X → H → Prop), eps n ≤ pr (Function.uncurry D) →
    ∃ (u : Pattern H (1+8*b)) (L : PoolData d (8*t^b) (C*t^(2*b+1)) (A*t^b) P),
      L.m ≤ C*t^(b+1) ∧ L.SmallSet ∧
      eps (cost n (1+8*b)) ≤ pr (fun z : H × X =>
        record (D z.2) z.1 u ∧ L.captures (partner z.1 u)) := by
  obtain ⟨C,N,hC,H⟩ := Pool.common b hb A
  refine ⟨C,N,hC,?_⟩
  intro t ht hn p _ G H' X _ _ _ _ _ d n hp hg hd P D hD
  let T := PoolData d (8*t^b) (C*t^(2*b+1)) (A*t^b) P
  have h (x : X) : ∃ L : T, eps (n+1) ≤ pr (D x) →
      L.m ≤ C*t^(b+1) ∧ L.SmallSet ∧ ∀ [Nonempty (Subtype (D x))],
        99/100 ≤ pr (fun a : Fin (1+8*b) → Subtype (D x) =>
          L.captures (fun i => a i)) := by
    by_cases hx : eps (n+1) ≤ pr (D x)
    · obtain ⟨y,hy⟩ := Cube.pr_exists ((eps_pos _).trans_le hx)
      let _ : Nonempty (Subtype (D x)) := ⟨⟨y,hy⟩⟩
      obtain ⟨S,T',m,hm,U,hT,hS,hU,hr⟩ :=
        H t ht hn hp hg hd (fun a : Subtype (D x) => P a)
      exact ⟨⟨S,T',m,U⟩,fun _ => ⟨hm,⟨hT,hS,hU⟩,fun {_} => hr⟩⟩
    exact ⟨⟨∅,∅,0,Fin.elim0⟩,fun h => (hx h).elim⟩
  choose L hL using h
  obtain ⟨x,u,hx,hu⟩ := freeze D hD (k:=1+8*b) (fun x v => (L x).captures v)
    (fun x hx => (hL x hx).2.2)
  exact ⟨u,L x,(hL x hx).1,(hL x hx).2.1,
    hu.trans (Cube.pr_mono fun _ hv => ⟨hv.2.2,hv.2.1⟩)⟩

#print axioms select
end Cyclic.Orders.Joint.Pilot
end
