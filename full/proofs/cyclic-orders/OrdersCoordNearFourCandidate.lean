import OrdersNearFourDefs

/-! Finite frequency candidates, carrying both the taper variable
and the frequency in the same units as the discrete Fourier transform. -/
noncomputable section
namespace Cyclic.Orders.NearFour
set_option autoImplicit false

structure Candidate (m : ℕ) where
  I : Type
  [fintype : Fintype I]
  card : Fintype.card I ≤ 2^m
  y : I → ℝ
  α : I → ℝ

attribute [instance] Candidate.fintype

end Cyclic.Orders.NearFour
