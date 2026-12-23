import OrdersDefs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A simultaneous normalization of all labelled slots. The dimension
R controls their rational spans, while all scalar projections and
the derivative lists use one Euclidean coordinate system. -/

noncomputable section
namespace Cyclic.Orders
open Finset Module
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {Ω H V : Type} [Fintype Ω] [AddCommGroup H] [Fintype H]
  [AddCommGroup V] [Module ℚ V] {m R : ℕ}

abbrev WhiteSpace (R : ℕ) := EuclideanSpace ℝ (Fin R)

structure White (ν : Law Ω) (X : Fin m → Ω → H) (q : H → V)
    (Z : Fin m → H → WhiteSpace R) : Prop where
  mean : ∀ i (v : WhiteSpace R), ν.avg (fun ω => ⟪v,Z i (X i ω)⟫) = 0
  probe : ∀ v : WhiteSpace R, ‖v‖ = 1 →
    (∑ i, ν.avg (fun ω => ⟪v,Z i (X i ω)⟫ ^ 2)) = (m:ℝ)
  trace : (∑ i, ν.avg (fun ω => ‖Z i (X i ω)‖^2)) = (m:ℝ)*R
  rel : ∀ c : Fin m → ℚ, (∀ ω, 0 < ν.mass ω → ∑ i, c i • q (X i ω) = 0) →
    ∀ ω, 0 < ν.mass ω → ∀ v : WhiteSpace R, ∑ i, (c i:ℝ) * ⟪v,Z i (X i ω)⟫ = 0
  rank : ∀ i, On q (fun x => 0 < (ν.map (X i)).mass x) (R+1)
  diff : ∀ {B : H → H → Prop} {L R₀ : ℕ}, DiffList q B L R₀ →
    ∀ i j : Fin m, ∀ u : H, ∃ W : Fin L → Submodule ℝ (WhiteSpace R),
      (∀ t, Module.finrank ℝ (W t) ≤ R₀+1) ∧
        ∀ x, B u x → ∃ t, Z j (x+u) - Z i x ∈ W t

end Cyclic.Orders
end
