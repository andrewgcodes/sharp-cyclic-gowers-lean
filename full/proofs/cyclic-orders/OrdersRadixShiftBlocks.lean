import OrdersRadixTrialMode

/-! Assign a quadratic list of offsets to a linear number
of blocks. Pad only unused slots. Every block measures the same
mode at the same low translation and the same progression. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open Rebase (Low visit)
open NearFour.Sweep (Seed site)
open ArrayLift (Placement JointReadout placedCost placedRate selected)
variable {P p K A B T m n : ℕ}
variable {W : Low p → ZMod P → ℂ} {ι : Type} {v : ι → ZMod P} {u : ι → Low p}
variable {U L : ℕ} {z : Seed P} {x b b' : Low p} {w : ι → ZMod P} {ε : ℝ}


structure ShiftBlocks [NeZero P] [NeZero p] (U A L n T : ℕ)
    (W : Low p → ZMod P → ℂ) (z : Seed P) (x : Low p) (w : ι → ZMod P) where
  slot : ι ↪ Fin (U*n) × Fin n
  offset : Fin (U*n) → Fin n → ZMod P
  agrees : ∀ i, offset (slot i).1 (slot i).2 = w i
  block : ∀ r, JointReadout 3 A L n (trialSignal (T:=T) W z x (offset r))

lemma pack_offsets [Fintype ι] (hw : Fintype.card ι ≤ U*n^2) (w : ι → ZMod P) :
    ∃ (e : ι ↪ Fin (U*n) × Fin n) (f : Fin (U*n) → Fin n → ZMod P),
      ∀ i, f (e i).1 (e i).2 = w i := by
  have hc : Fintype.card ι ≤ Fintype.card (Fin (U*n) × Fin n) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_assoc,← sq]
    exact hw
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let g := Function.extend e w (fun _ => 0)
  refine ⟨e,fun r j => g (r,j),?_⟩
  intro i
  change g (e i) = w i
  exact e.injective.extend_apply _ _ _

theorem Mode.blocks [NeZero P] [NeZero p] [Fintype ι] (h : Mode P p K n W)
    (hn : 1 ≤ n) (hb : 1 ≤ B) (hT : T ≤ 2^(B*n))
    (hw : Fintype.card ι ≤ U*n^2) (z : Seed P) (x : Low p) (w : ι → ZMod P) :
    Nonempty (ShiftBlocks U (placedCost 3 (K+2) B) (placedRate 3 (K+2) B) n T W z x w) := by
  obtain ⟨e,f,hf⟩ := pack_offsets hw w
  exact ⟨⟨e,f,hf,fun r => Classical.choice (h.trials hn hb hT le_rfl z x (f r))⟩⟩

#print axioms pack_offsets
#print axioms Mode.blocks

end Cyclic.Orders.Joint.Radix
end
