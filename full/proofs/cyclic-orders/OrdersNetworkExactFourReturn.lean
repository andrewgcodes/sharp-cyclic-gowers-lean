import OrdersNetworkExactFourReturnBox
import OrdersNetworkExactFourReturnTranslate
import OrdersNetworkExactFourReturnWeighted

/-! Spectral descent from four successful corner phases to a single
guarded cubic. Averaging the squared local test over translations
performs Parseval directly against the original derivative. Taking
two independent kernel shifts keeps the original support budget. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p d n L : ℕ} [NeZero p] {w : ZMod p → ℝ} {γ : Fin d → ZMod p}

open Smoothing

theorem spectral_return {f : ZMod p → ℝ} (hn : 4 ≤ n) (hf : Glue.unit f)
    (hw : Kernel γ n L w) (hs : Selected n f (Bohr γ (eps n))) :
    ∃ (g : ZMod p → ℂ) (a : ZMod p) (P : Finset (ZMod p)),
      Guarded n g ∧ (∀ ξ ∈ P, InBox γ L ξ) ∧ Bdd (fun x => (f x:ℂ) * conj (g (a+x))) ∧
      eps (12*n) ≤ 𝔼 i, 𝔼 j, ∑ ξ ∈ P,
        ‖hat (delta i (delta j (fun x => (f x:ℂ) * conj (g (a+x))))) ξ‖^2 := by
  obtain ⟨B,S,T,hB,hS,h⟩ := hs
  have hb : ∀ i, Bdd (B i) := fun i => (hB i).1
  obtain ⟨a,ha⟩ := Smoothing.translate hw hn hb hS h
  have hg := Smoothing.erase_unit hb hf a
  refine ⟨B 0,a,band γ L,hB 0,fun ξ hξ => (mem_filter.mp hξ).2,hg 0,?_⟩
  rw [show 12*n = (3*n)*4 by omega,eps_pow]
  exact (pow_le_pow_left₀ (eps_pos _).le ha 4).trans
    ((collapse hw hg).trans (diag_bound hw (Smoothing.erase f B a 0)))

#print axioms spectral_return

end Cyclic.Orders.NearFour.Exact.Cubic
end
