import OrdersRadixBlockSamples

/-! Use the terminal density exponent to choose one profile
for all projections. The shift tables, low translation and signals
are the ones supplied by the original measurement. -/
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
open Sharp (eps)
open Response (Point)
variable {a r j : ℕ} {width : Fin r → ℕ} {axis : Fin r → Fin 3}
  {q : (i : Fin r) → Low p → Fin (width i) → ℝ} {E : Point (ZMod p) → Prop}
  {M : Measurements p P width}


theorem Mode.enlarge [NeZero P] [NeZero p] (h : Mode P p K n W) (hk : K ≤ A) :
    Mode P p A n W := by
  obtain ⟨d,hd,G,hg,hr,hl,hs,h₁,h₂,hp,rest⟩ := h
  exact ⟨d,hd.trans (Nat.mul_le_mul_right _ hk),G,hg,hr,hl,hs,h₁,h₂,
    hp.enlarge hk le_rfl,rest⟩

def blockCost (a r B : ℕ) := placedCost 3 (density a r+2) B

def blockRate (a r B : ℕ) := placedRate 3 (density a r+2) B

abbrev Measurements.Blocks [NeZero P] [NeZero p] (M : Measurements p P width)
    (a U B n j : ℕ) (z : Seed P) :=
  ∀ i, ShiftBlocks U (blockCost a r B) (blockRate a r B) n (sampleLength a r n j)
    (M.signal i) z (-M.move i) (M.shiftAt i)

theorem Measurements.Valid.blocks [NeZero P] [NeZero p] (h : M.Valid a n axis q E)
    (hn : 1 ≤ n) (hb : 1 ≤ B) (hT : sampleLength a r n j ≤ 2^(B*n))
    (hw : (∑ i, width i) ≤ U*n^2) (z : Seed P) :
    Nonempty (M.Blocks a U B n j z) := by
  refine ⟨fun i => Classical.choice ?_⟩
  have hi : Fintype.card (Fin (width i)) ≤ U*n^2 := by
    rw [Fintype.card_fin]
    exact (Finset.single_le_sum (f:=width) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hw
  have hk : fee (density a i.val) ≤ density a r := (Nat.le_succ _).trans (fee_bound a i)
  have hm := (h i).2.1.1.enlarge hk
  exact hm.blocks hn hb hT hi z (-M.move i) (M.shiftAt i)

#print axioms Mode.enlarge
#print axioms Measurements.Valid.blocks

end Cyclic.Orders.Joint.Radix
end
