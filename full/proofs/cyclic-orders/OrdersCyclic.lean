import OrdersHaar
import OrdersGowersRegular
import OrdersFiniteReduction
import OrdersScale

/-! Explicit reduction of the all-order cyclic theorem to the prime
regularity statement. The Haar part requires no regularity input. -/
noncomputable section
namespace Cyclic.Orders
open Nil Module
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

theorem haar_tests (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {d : ℕ} (G : Nil.Model d), G.step = k →
      ∀ (F : G.Readout), (∀ x, ‖F x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      δ^(2^(k+1):ℕ) ≤ ‖G.meanCube (k+1) F‖ →
      ∃ W : Submodule ℚ (VecQ d), G.ideal W ∧
        (finrank ℚ (VecQ d ⧸ W) : ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧
        ∃ A : G.Readout, (∀ x, ‖A x‖ ≤ 1) ∧ G.invariantBy W A ∧
          (δ/2)^C ≤ ‖G.pairing F A‖ := by
  obtain ⟨a,ha,H⟩ := haar_bound k hk
  obtain ⟨C,hC,h⟩ := scale a (2^(k+1)) ha (Nat.succ_le_of_lt (by positivity))
  refine ⟨C,hC,?_⟩
  intro d G hs F hf δ hδ hu hm
  obtain ⟨n,hn,he,hd,hb⟩ := h δ hδ hu
  obtain ⟨W,hW,hw,A,hA,hi,hp⟩ := H hn G hs F hf (he.trans hm)
  exact ⟨W,hW,(Nat.cast_le.mpr hw).trans hd,A,hA,hi,hb.trans hp⟩

theorem finite_of_regularity {s : ℕ} (hs : 2 ≤ s) (h : Nil.Regular.Regularity s) :
    Nil.Transfer.FinitePrime s :=
  Nil.Regular.prime_transfer hs (haar_bound _ (by omega)) h

theorem cyclic_of_regularity {s : ℕ} (hs : 2 ≤ s) (h : Nil.Regular.Regularity s) :
    CyclicUpper s :=
  cyclic_of_prime hs (finite_of_regularity hs h)

#print axioms haar_tests
#print axioms finite_of_regularity
#print axioms cyclic_of_regularity
end Cyclic.Orders
end
