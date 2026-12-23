import OrdersLowerCenter
import OrdersLowerJoin
import OrdersLowerReduce

/-! Cancellation against an observable on a suspension, with the
dimension tested on the original model. The same free sequence works
for all smaller dimensions and all fixed local tests. -/
noncomputable section
namespace Cyclic.Orders.Nil.Lower
open Balance
open Period (H tick tick_mul)
open scoped ComplexConjugate Classical BigOperators
set_option autoImplicit false
open Sharp (Z)
variable {d m r e : ℕ} {G : Model d}
variable {u : ∀ p : ℕ, [NeZero p] → Cycle (model m r) p}
variable {F : (model m r).Readout}

theorem clock_mixed_source (hm : 1 ≤ m) (hr : 1 ≤ r) (hu : JointFree u) (hf : Pure m r F)
    (J : Model e) (he : e < dim m r) (B : (H J).Readout) (hB : LocalTest J B)
    {ε : ℝ} (hε : 0 < ε) (G : Model d) : Joining.clockUniform u F B ε G := by
  apply Joining.clock_descend hu _ hε G
  intro a K π ψ hπ hψ hs
  exact Joining.mixed_clock_zero hf hB hπ hψ (clock_center hm hr π ψ hπ hψ he hs)

theorem clock_mixed_hom (hm : 1 ≤ m) (hr : 1 ≤ r) (hu : JointFree u) (hf : Pure m r F)
    (J : Model e) (he : e < dim m r) (B : (H J).Readout) (hB : LocalTest J B)
    {ε : ℝ} (hε : 0 < ε) (π : G.Hom (model m r)) (ψ : G.Hom (H J))
    (hπ : Continuous π.toFun) (hψ : Continuous ψ.toFun) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p → ∀ g : Cycle G p,
      (∃ z : ℤ, tick J (ψ.toFun (g.path 1)) = 1 / (p:ℝ) + z) →
      (∀ n, (model m r).EquivMod (π.toFun (g.path n)) ((u p).path n)) →
      ‖𝔼 x, F ((model m r).project ((u p).rep x)) *
        conj (B ((H J).project (ψ.toFun (g.rep x))))‖ ≤ ε :=
  clock_mixed_source hm hr hu hf J he B hB hε G π ψ hπ hψ

theorem clock_mixed_small (hm : 1 ≤ m) (hr : 1 ≤ r) (hu : JointFree u) (hf : Pure m r F)
    (J : Model e) (he : e < dim m r) (B : (H J).Readout) (hB : LocalTest J B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ h : Cycle (H J) p, Ticking J h →
      ‖𝔼 x, F ((model m r).project ((u p).rep x)) *
        conj (B ((H J).project (h.rep x)))‖ ≤ ε :=
  by
    obtain ⟨P,hP⟩ := clock_mixed_hom hm hr hu hf J he B hB hε
        (Joining.component (model m r) (H J) false) (Joining.component (model m r) (H J) true)
        (Joining.component_continuous _ _ false) (Joining.component_continuous _ _ true)
    refine ⟨P,?_⟩
    intro p _ hp ht j hj
    let g := Joining.combine (u p) j
    have e₁ (n : ℤ) : (Joining.component (model m r) (H J) false).toFun (g.path n) =
        (u p).path n := Joining.component_eq (u p) j false n
    have e₂ (n : ℤ) : (Joining.component (model m r) (H J) true).toFun (g.path n) =
        j.path n := Joining.component_eq (u p) j true n
    have htick : Joining.OnTick (Joining.component (model m r) (H J) true) g := by
      unfold Joining.OnTick
      rw [e₂]
      exact hj
    have hv := hP p hp ht g htick (fun n => by rw [e₁])
    simpa only [Cycle.rep,e₂] using hv

#print axioms clock_mixed_hom
#print axioms clock_mixed_small
end Cyclic.Orders.Nil.Lower
end
