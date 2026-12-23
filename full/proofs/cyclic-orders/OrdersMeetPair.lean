import OrdersMeetSurface

/-! A single family of bounded directions and an
actual surface for every sufficiently large two-variable ordered
table at the original scale. No assumption on the primality of
the small cyclic modulus is made. -/
noncomputable section
namespace Cyclic.Orders.Joint.Meet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]



open Cyclic.Orders.NearFour.PairProof (Surface)

theorem pair :
    ∃ J K B C N : ℕ, 1 ≤ J ∧ tagCost J ≤ K ∧ 1 ≤ B ∧ 1 ≤ C ∧
    ∀ {n e d l : ℕ}, N ≤ n → 2 ≤ n → d ≤ n^3 → e ≤ n → l ≤ n^2 →
    ∀ {W : Vec d} {F : Ordered.Row 2 (Spread.Cycle l) ℝ},
      Coefficients.chain (NearFour.Exact.Spectral.boxBalls e W) 2 n F →
    let u := C*n^3
    ∃ R : Digits.Pair B C J (4*K) n e W F,
    ∃ (X : AxisFamily (K*n) (lift R.readout.z)) (U : Vec (u+u+u+u)),
      Bounded _ X ∧ Nonempty (Surface (tagCost J*n) n X (scaled R) U) := by
  obtain ⟨J,hJ,h⟩ := Digits.pair
  obtain ⟨K,hK,hs⟩ := surface J
  obtain ⟨B,C,N,hB,hC,hp⟩ := h (4*K)
  refine ⟨J,K,B,C,N,hJ,hK,hB,hC,?_⟩
  intro n e d l hN hn hd he hl W F hF u
  obtain ⟨R⟩ := hp hN hn hd he hl hF
  exact ⟨R,hs hn le_rfl R⟩

#print axioms pair
end Cyclic.Orders.Joint.Meet
end
