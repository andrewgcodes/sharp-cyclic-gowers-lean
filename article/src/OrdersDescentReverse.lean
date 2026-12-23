import OrdersDescentReverseFace
import OrdersCoordVariableRow
import OrdersControlReversePrune

/-! Terminal moment extraction. Pruning keeps half of the input
density. The row test is applied separately to every retained pattern,
so that no list has to contain lower models for all patterns at once.
Projection to one fixed face costs no further density. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact Propagate UpperBox
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

theorem reverse_event (k j a b : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (he : Exact (j-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → n ≤ L → ∀ {T : Domain p a b → Domain p a b → ℝ}
      {A : Domain p a b → Prop} {E : Params k (Domain p a b) → Prop},
      Choice j L T → eps n ≤ Cube.pr E → (∀ c, E c → inside A c) → ReverseStage k j L T E →
      ∃ d ≤ L, ∃ F : Fin d → Domain p a b → ℝ, (∀ i, NP j L (F i)) ∧
        eps (n+1) ≤ Cube.pr (event (k:=k-j) A T
          (Thick (npBalls _ (j-1) (L^C)) (L^C) (IBox (L^C) F))) := by
  obtain ⟨r,hr,prune⟩ := reverse_prune k
  obtain ⟨s,_,test⟩ := Variable.row_pattern k j a b hj he
  obtain ⟨u,_,hu⟩ := exists_subset_card_eq (s := (univ : Word k)) (by simpa using hjk)
  have rate := ((Rate.self.pow r).add ((Rate.self.mul Rate.self).add Rate.self)).pow s
  obtain ⟨C,hC,hsize⟩ := rate.add (Rate.self.add (Rate.const k))
  refine ⟨C,hC,?_⟩
  intro L hL
  let D := L^r + (L*L+L)
  have hlo : L^r ≤ D := Nat.le_add_right _ _
  obtain ⟨R,hR⟩ := test D ((hL.trans (le_pow hr)).trans hlo)
  have hbound : D^s + (L+k) ≤ L^C := hsize L hL
  have hs : D^s ≤ L^C := (Nat.le_add_right _ _).trans hbound
  have hb : L+k ≤ L^C := (Nat.le_add_left _ _).trans hbound
  refine ⟨R,?_⟩
  intro n p _ hp hn T A E hT hE ha hr
  obtain ⟨d,hd,F,hF,hit⟩ := hr
  obtain ⟨E',hsub,hdens,z,hz,hgood⟩ := prune hL hn hd hT hE hit
  refine ⟨d,hd,F,hF,?_⟩
  rw [← pr_upperProj u hu]
  refine hdens.trans (Cube.pr_mono ?_)
  intro c hc
  have hnp : ∀ w, NP j D (frozen F (z c) T c w) := by
    intro w
    exact (frozen_np hF hT _ _ w).mono
      ((Nat.add_le_add_right (Nat.mul_le_mul_right L hd) L).trans (Nat.le_add_left _ _))
  have hpr : eps D ≤ Cube.pr (fun y => Variable.eval (frozen F (z c) T c) y = 0) := by
    rw [frozen_prob]
    exact (eps_le hlo).trans (hgood c hc).2
  have hrow := Variable.near_mono (hR hp _ hnp hpr u hu.le) hs
  obtain ⟨hinside,hbox⟩ := projected u hu _ (hz c) (ha c (hsub c hc)) hrow
  exact ⟨hinside,hbox.mono le_rfl (fun _ h => h.mono hb)⟩

#print axioms reverse_event_zero
#print axioms reverse_event
end Cyclic.Orders.Agreement
end
