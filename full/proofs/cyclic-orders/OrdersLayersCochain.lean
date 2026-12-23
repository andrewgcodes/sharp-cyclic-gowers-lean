import OrdersLayersResidual
import OrdersDenomFilling
import OrdersFibreCoarse

/-! Metric cochain integration and terminal finite-alphabet correction
at every positive order over sufficiently large prime powers. -/
noncomputable section
namespace Cyclic.Orders.Agreement
set_option autoImplicit false

theorem metric_cochain (k a b : ℕ) (hk : 1 ≤ k) : MetricCochain k a b :=
  metric_cochain_of_global k a b (coarse_global k hk) (sparse_filling k hk)

theorem terminal_alphabet (k a b : ℕ) (hk : 1 ≤ k) : TerminalAlphabet k a b :=
  terminal_alphabet_of_global k a b (coarse_global k hk)

#print axioms metric_cochain
#print axioms terminal_alphabet
end Cyclic.Orders.Agreement
end
