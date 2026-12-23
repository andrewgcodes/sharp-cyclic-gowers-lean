import OrdersPackUnion

/-! Include every bounded kernel vector, for arbitrary labels
and arbitrary subsets of coarse-only slots. Pure witnesses for
each nonzero direction use the complete-coordinate family. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space step real)
open Cyclic.Orders.Joint.Activation (fill take live)
open NearFour.Metric (Close)
namespace Return.Anchored
variable {p : ℕ} [Fact (Nat.Prime p)] {H m n l w g x j k A J K t b : ℕ}
    {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → ℝ}
    {Z : Return H m n l w g x j D F} (Y : Z.Anchored k A J K t b)
    {I : Type} [Fintype I] {d : ℕ}
open Cyclic.Orders.Joint.Probe (allCorners incidences)
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (Active missing)
open Cyclic.Orders.Joint.Pilot (Star)

open Cyclic.Orders.Joint.Activation (ListData)
open Cyclic.Orders.Joint.Catalogue (Lawful Fails)
variable {B s : ℕ} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
   {π : E →+ G} {R : ℝ}
open NearFour.ShortGrid (Coeff)
open NearFour.Slope (Gap)
variable {r u v C N P : ℕ} {X : ZMod p → Vec d} {L : ℝ}


namespace Plan
variable {Y}
open Cyclic.Orders.Joint.Scale (paired density pairCost pairError AffineAt Budget
    remaining cutoffBits metricBits totalBits errorBits secondCost)
variable {m₁ m₂ l₀ i₀ : ℕ}
open Cyclic.Orders.Joint.Response.Board.Chosen.Clocks (probeCost)
variable {v' P' N' : ℕ} (Q : Y.Plan u v P N r ((2:ℝ)^l₀))
open Align (Includes Clock)
variable {Q} {e : ℕ} {T : Joint.Chart.Data u (2^N) C Q.visible.X} (M : Q.Tables e T)
open Denom.Exact (ev)
open Joint.Activation (outer)
variable {M} {m' K' C' g' : ℕ} {X' : ZMod p → Vec d}
  (F₀ : Fresh M X' m' K' C')
open Joint.Capacity (repeats)
variable {h : ℕ}
namespace Packet

abbrev Digits (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) :=
  ∀ i, Coeff (Q.roleList i).d

def kernels (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) (j : ℕ) : Finset (Digits Q) :=
  (Fintype.piFinset (fun i => Capacity.offsets (Q.roleList i).d j)).filter
    (fun z => ∀ i, ev (Q.roleList i).U (z i) = 0)

theorem kernels_iff (z : Digits Q) :
    z ∈ kernels Q g' ↔
      (∀ i k, (z i k).natAbs ≤ 2^g') ∧ ∀ i, ev (Q.roleList i).U (z i) = 0 := by
  simp only [kernels,mem_filter,Fintype.mem_piFinset,Capacity.offsets,mem_Icc,← abs_le,
    Int.abs_eq_natAbs]
  norm_cast

abbrev FormalIndex (Q : Y.Plan u v P N r ((2:ℝ)^l₀)) (j : ℕ) :=
  ↥(kernels Q j) × (Fin 3 → ZMod p) × (Fin 3 → Bool)

variable (M) in
def kernelPacket (h g' : ℕ) : Packet M g' h where
  I := FormalIndex Q g'
  fin := inferInstance
  letter i := Plan.formal M i.2.1 i.1.val (fun a => i.2.2 a = true)
    ((kernels_iff _).mp i.1.property).1 ((kernels_iff _).mp i.1.property).2
  plenty := by
    intro j i _
    refine ⟨univ,?_,fun _ => 0,?_⟩
    · rw [card_univ,ZMod.card]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    intro x _
    refine ⟨(i.1,Pi.single j x,fun _ => true),?_,rfl,rfl,?_⟩
    · exact Pi.single_eq_same _ _
    intro k hk
    exact .inr ⟨rfl,Pi.single_eq_of_ne hk _⟩

def Formal (P₀ : Packet M g' h) :=
  ∀ (y : Fin 3 → ZMod p) (z : Digits Q) (u : Fin 3 → Bool),
    z ∈ kernels Q g' → ∃ s, P₀.Member s ∧ s.sym.out = 0 ∧ s.sym.y = y ∧
      s.z = z ∧ (∀ i, s.full i ↔ u i = true)

theorem all_formal (h j : ℕ) : Formal (kernelPacket M h j) := by
  intro y z a hz
  let i : FormalIndex Q j := (⟨z,hz⟩,y,a)
  exact ⟨_,⟨i,rfl⟩,rfl,rfl,rfl,fun _ => Iff.rfl⟩

#print axioms all_formal
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
