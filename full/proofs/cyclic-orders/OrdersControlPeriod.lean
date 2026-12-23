import OrdersControlReadout
import OrdersControlTranslate
import ControlPeriod

/-!
# Periodic suspension in arbitrary finite degree

The model is fixed before the period and curve. Its dimension is one
plus the sum of the original weights, and its step is unchanged whenever
the original step is positive. The decoder bound is uniform in the
curve coefficients, period, block offset and translation.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open Cyclic.Control.Period (Cut)
set_option autoImplicit false
variable {d : ℕ}

theorem suspend (G : Model d) (B L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {u : ℤ → Vec d}, G.Curve u →
      ∀ {F}, G.Decoder 1 L F → ∀ {ρ}, Cut B ρ → ∀ (t : ZMod N) (m : ℕ),
        ∃ g F', (H G).Linear N g ∧ (H G).Decoder 1 C F' ∧
          ∀ x : ZMod N, F' ((H G).orbit g x) =
            (ρ ((x-t).val/N) : ℂ) * F (u (↑(x-t).val + (m:ℤ))) := by
  obtain ⟨K,hK,hread⟩ := readout_bound G B L hL
  obtain ⟨C,hC,htrans⟩ := translate (H G) K (zero_le_one.trans hK)
  refine ⟨C,hC,?_⟩
  intro N _ u hu F hF ρ hρ t m
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨p,hp,he⟩ := stretch hu N m
  obtain ⟨a,γ,ha,hγ,hi,hprod⟩ := hp.reduce
  obtain ⟨g,F',hg,hF',ht⟩ := htrans (hread hF ha hρ) (flow_linear hγ hi) t
  refine ⟨g,F',hg,hF',fun x => ?_⟩
  have hs : ((x-t).val:ℝ)/N ∈ Set.Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hN).mpr (Nat.cast_lt.mpr (x-t).val_lt)⟩
  rw [ht,flow_orbit hγ,readout_flow hγ hi hF _ _ hs,hprod,he _ (↑(x-t).val + (m:ℤ))]
  rw [mul_div_cancel₀ _ hN.ne',Int.cast_add,Int.cast_natCast,Int.cast_natCast]

/-- The integer curve may live on a cover with no prime period.
Only the representatives on the complete source block are used. -/
theorem pull_block (G : Model d) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N p : ℕ} [NeZero N] [NeZero p] {u : ℤ → Vec d},
      G.Curve u → ∀ {F}, G.Decoder 1 L F → ∀ (t : ZMod N) (m : Fin (Gowers.copies N p)),
        ∃ g F', (H G).Linear N g ∧ (H G).Decoder 1 C F' ∧
          ∀ x : ZMod N, F' ((H G).orbit g x) =
            Gowers.pullTest t m.val (fun y : ZMod p => F (u y.val)) x := by
  obtain ⟨C,hC,h⟩ := suspend G 1 L hL
  refine ⟨C,hC,?_⟩
  intro N p _ _ u hu F hF t m
  obtain ⟨g,F',hg,hF',he⟩ := h hu hF Control.Period.circle_cut t (N*m.val)
  refine ⟨g,F',hg,hF',fun x => ?_⟩
  have hlt : (x-t).val + N*m.val < p := by
    have hs := Nat.mul_le_mul_left N m.isLt
    rw [Nat.mul_succ] at hs
    have := Gowers.copies_upper N p
    have := (x-t).val_lt
    omega
  rw [he,Gowers.pullTest,Gowers.atBlock,ZMod.val_natCast_of_lt hlt,Nat.cast_add]
  rfl

#print axioms dim_eq
#print axioms step_eq
#print axioms suspend
#print axioms pull_block
end Cyclic.Orders.Nil.Period
