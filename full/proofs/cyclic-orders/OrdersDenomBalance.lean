import OrdersDenomBalanceTruncate
import OrdersDenomBalanceApprox

/-! Simultaneous transfer of tests and of a readout constant on the
removed filtration level. The period and numerical test values stay
unchanged. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p : ℕ} {G : Model d} {H : Model e}

namespace Balance

theorem truncate_readout (G : Model d) (k : ℕ) (F : G.Readout)
    (hf : ∀ x, G.level (k+1) x → ∀ y, F (G.leftAction x y) = F y) :
    ∃ (e : ℕ) (J : Model e), J.step = k ∧
      ∃ (π : G.Hom J) (hπ : Model.Strict π) (f : J.Readout),
        (∀ x, π.toFun x = 0 ↔ G.level (k+1) x) ∧
        (∀ y, f (hπ.induced y) = F y) ∧
        (∀ {p : ℕ} [NeZero p] (g : Cycle G p), (g.map π).mean f = g.mean F) ∧
        ∀ S : Finset (Test J), ∃ T : Finset (Test G), ∀ {p : ℕ} (g : Cycle G p),
          Avoid T g.path → Avoid S (g.map π).path := by
  obtain ⟨e,J,hJ,π,hπ,hker,ha⟩ := truncate G k
  obtain ⟨f,he⟩ := hπ.descend F (fun x hx => hf x ((hker x).mp hx))
  exact ⟨e,J,hJ,π,hπ,f,hker,he,fun g => g.map_mean_eq π he,ha⟩

#print axioms truncate
#print axioms truncate_readout
#print axioms approx_modes
end Balance
end Cyclic.Orders.Nil
end
