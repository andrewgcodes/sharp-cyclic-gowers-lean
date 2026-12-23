import OrdersArityThrough

/-! Expose both unit heights, the least period
and the shared normalized metric bounds on the same witness.
The equivalence has no lower-order premise. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Gowers.Glue (unit X energy energy_axis axis)
open Cyclic.Orders.Flag (avg der)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false
variable {d n m b C K : ℕ}


def Simultaneous (s : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
    ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
    ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
      ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧
        G.Rationality 1 ∧ G.PresentationHeight 1 ∧
      ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
      ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
        (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
        (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖

theorem simultaneous_iff (s : ℕ) : Simultaneous s ↔ Goal.Combined s := by
  constructor
  · rintro ⟨C,hC,H⟩
    refine ⟨C,fun _ => 1,hC,fun _ => le_rfl,?_⟩
    intro N _ δ hδ f hf hu
    obtain ⟨d,hd,G,hstep,hG,_,_,a,ha,hret,F,L,hl,hw,hb,hρ⟩ := H N δ hδ f hf hu
    have hL : (L:ℝ) ≤ 1 :=
      (le_add_of_nonneg_left (norm_nonneg (F (G.project 0)))).trans (hb _)
    have hF (x) : ‖F x‖ ≤ 1 := (le_add_of_nonneg_right L.coe_nonneg).trans (hb x)
    exact ⟨d,hd,G,hstep,hG,a,ha,fun _ => hret,F,L,hL,hF,hl,hw,fun _ => hb,hρ⟩
  rintro ⟨C,_,hC,_,H⟩
  refine ⟨C,hC,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hstep,hG,a,ha,hret,F,L,_,_,hl,hw,hb,hρ⟩ := H N δ hδ f hf hu
  exact ⟨d,hd,G,hstep,hG,(G.rationality_iff _).mpr hG.lie_height,
    (G.presentation_iff _).mpr (by simpa using hG.group_height),a,ha,hret rfl,F,L,
    hl,hw,hb rfl,hρ⟩

theorem simultaneous_small (s : ℕ) (hs : 2 ≤ s) (hu : s ≤ 4) : Simultaneous s :=
  (simultaneous_iff s).mpr (small_orders s hs hu)

theorem simultaneous_of_reports (s : ℕ) (hs : 2 ≤ s)
    (h : ∀ j, 2 ≤ j → j+3 ≤ s → Lower j → ∃ b, 3 ≤ b ∧ PowerReports j b) :
    Simultaneous s :=
  (simultaneous_iff s).mpr ((through_reports h).combined hs)

#print axioms simultaneous_iff
#print axioms simultaneous_small
#print axioms simultaneous_of_reports

end Cyclic.Orders.Joint.Arity
end
