import OrdersPadSparse

/-! A pointwise model uses one bounded vector of lifted
characters and unrestricted real readout coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Padded
open Finset
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Metric (quotient)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I E : Type} [Fintype I] [AddCommGroup E]
  {S : Finset (I → ℤ)} {m q J k n s b : ℕ} {A : I → E} {F : I → ℝ}

structure Model (A : I → E) (F : I → ℝ) (N R : ℕ) where
  d : ℕ
  rank : d ≤ R
  D : ℕ
  lower : 1 ≤ D
  upper : D ≤ 2^(2*N)
  B : Vec d
  v : I → Vec d
  L : Fin d → E →+ ℝ
  bound : ∀ i j, |v i j| ≤ (2:ℝ)^(24*N+6)
  residue : ∀ i j, quotient (v i j) = quotient (L j (A i))
  output : ∀ i, D • F i = ∑ j, B j * v i j

variable {d D N R : ℕ}

theorem restrict (L : E →+ Z m) (S : Finset (I → ℤ)) (hd : d ≤ R)
    (hD : 1 ≤ D) (hD' : D ≤ 2^(2*N))
    (h : Slide.Listed (fun i => L (enlarge S A i)) (fun i => D • enlarge S F i)
      (24*N+6) d) : Nonempty (Model A F N R) := by
  obtain ⟨B,v,Q,hv,hq,he⟩ := h
  refine ⟨d,hd,D,hD,hD',B,fun i => v (some (.inl i)),fun j => (Q j).comp L,
    fun i => hv _,fun i j => ?_,fun i => ?_⟩
  · simpa only [live,AddMonoidHom.comp_apply] using hq (some (.inl i)) j
  simpa only [live] using he (some (.inl i))

#print axioms restrict
end Cyclic.Orders.Joint.Padded
end
