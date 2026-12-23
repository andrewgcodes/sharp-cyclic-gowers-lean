import OrdersDropNearFourAssembly
import OrdersNetworkNearFour
import OrdersShortNearFourWidths

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Module Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

theorem capacitySharp (b : ℕ) (hb : 1 ≤ b) : SharpCapacity b :=
  Extract.sharpOf hb (capacity b hb) dualWidths

theorem capacityReal (b : ℕ) (hb : 1 ≤ b) : RealCapacity b :=
  Extract.realOf (capacitySharp b hb)

theorem capacityExact (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {I : Type} [Fintype I] [Nonempty I] {d d₀ : ℕ}, d ≤ A*t^b → d₀ ≤ A*t^b*t →
    ∀ (P : I → Fin d → ℝ) (W : Fin d₀ → ℝ),
    ∃ (k : ℕ) (U : Fin k → ℝ), k ≤ C*(d₀+d*t) ∧
      99/100 ≤ Cube.pr (fun j : Fin (1+8*b) → I => ∀ v, (∀ i, ∃ x y,
        IBox (A*t^b) (P (j i)) x ∧ IBox (A*t^b) W y ∧ x+y=v) → IBox (C*t^b) U v) := by
  obtain ⟨C,hC,h⟩ := capacitySharp b hb A ha
  refine ⟨C+C,by omega,?_⟩
  intro t ht I _ _ d d₀ hd hd₀ P W
  by_cases hz : d₀+d*t = 0
  · have hw : d₀ = 0 := by omega
    have hv : d = 0 := (Nat.mul_eq_zero.mp (by omega : d*t=0)).resolve_right (by omega)
    subst d d₀
    refine ⟨0,Fin.elim0,Nat.zero_le _,?_⟩
    have hp : (99:ℝ)/100 ≤ Cube.pr (fun _ : Fin (1+8*b) → I => True) := by
      rw [Cube.pr_true]; norm_num
    refine hp.trans (Cube.pr_mono fun j _ v h => ?_)
    obtain ⟨_,_,⟨z,_,rfl⟩,⟨w,_,rfl⟩,rfl⟩ := h ⟨0,by omega⟩
    simpa [ev] using IBox.zero (Fin.elim0 : Fin 0 → ℝ) ((C+C)*t^b)
  · obtain ⟨k,U,hk,hu⟩ := h t ht hd hd₀ P W
    refine ⟨k,U,hk.trans ?_,hu.trans (Cube.pr_mono fun j hj v hv =>
      (hj v hv).mono (Nat.mul_le_mul_right _ (by omega)))⟩
    rw [add_mul,←mul_add]
    exact Nat.mul_le_mul_left _ (by omega)

#print axioms capacitySharp
#print axioms capacityReal
#print axioms capacityExact
end Cyclic.Orders.NearFour
end
