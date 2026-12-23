import OrdersDenomIsometry
import OrdersDenomDifference

/-! Simultaneous whitening and the rational rank link, valid over an
arbitrary rational target, including a degenerate law of rank zero. -/

noncomputable section
namespace Cyclic.Orders
open Finset Module
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {Ω H V : Type} [Fintype Ω] [AddCommGroup H] [Fintype H]
  [AddCommGroup V] [Module ℚ V] {m R : ℕ}

open Whitening

theorem whiten (ν : Law Ω) (X : Fin m → Ω → H) (q : H → V) :
    ∃ R : ℕ, ∃ Z : Fin m → H → WhiteSpace R, White ν X q Z := by
  obtain ⟨φ,hφ⟩ := normalized_probes ν X q
  have hp := probe_eq ν X q φ hφ
  refine ⟨width ν X q,centered φ ν X q,zero_mean φ ν X q,hp,trace_eq ν X _ hp,
    relation φ ν X q,support_dual ν X q,?_⟩
  intro B L R₀ h i j u
  exact difference (transform φ) (offset φ ν X q) h i j u

#print axioms whiten
end Cyclic.Orders
end
