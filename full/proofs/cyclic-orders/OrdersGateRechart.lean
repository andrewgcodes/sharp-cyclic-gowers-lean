import OrdersGateGenerate

/-! One lift on the entire supplied graph with an actual
generator list. Its width is charged to discrepancy growth
alone. The character list uses the initial graph. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

open Test (Tests Sparse horizon)
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J s n : ℕ} {A : I → Z m} {z : W → I} {o : I}
  {F : I → G} {u : (I → ℤ) → Z d}
open NearFour.Exact (sums sums_iff)
variable {T : Finset G} {R N : ℕ}

theorem rechart (h : Test.Sparse A z q J) (ho : A o = 0) (hf : F o = 0)
    (hk : J+2 ≤ 2^k) (hq : cost₀ k n ≤ q)
    (hN : 2 ≤ N) (ha : loss k ≤ 8*N) (hR : R ≤ 2^k) (hR' : R+1 ≤ (2^N)^3)
    (hc : Covered A F (5*N+q) (N*R)) :
    ∃ d ≤ R, ∃ (B : Fin d → G) (D : ℕ), 1 ≤ D ∧ D ≤ (2^N)^2 ∧
      (∀ i, B i ∈ sums (2^N) (attained A F q)) ∧
      ∃ (v : I → Vec d) (L : Fin d → Z m →+ ℝ), v o = 0 ∧
        Realized A (fun i => D • F i) B v L n (24*N+6) := by
  obtain ⟨d,hd,B,D,hD,hD',hb,u,hu⟩ := generate hc hN hR'
  refine ⟨d,hd,B,D,hD,hD',hb,?_⟩
  rw [show 24*N=3*(8*N) by ring]
  exact fit h ho hk hq (hd.trans hR) ha hu (by rw [hf,smul_zero])

#print axioms rechart
end Cyclic.Orders.Joint.Gate
end
