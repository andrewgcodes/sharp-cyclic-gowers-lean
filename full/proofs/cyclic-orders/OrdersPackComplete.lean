import OrdersPackEdge0
import OrdersPackEdge1
import OrdersPackEdge2
import OrdersPackFormal

/-! The alphabet is finite even when we include every legal
five-pair word in every direction. The number of those words
does not enter the density or the padding bound. -/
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

abbrev Words (F₀ : Fresh M X' m' K' C') (n : ℕ) := {q : Pairs p // Legal F₀ n q}

lemma words_finite (n : ℕ) : Finite (Words F₀ n) := by
  have hw (q : Words F₀ n) : q.val.weight ∈ Capacity.offsets 5 n := by
    apply Capacity.in_offsets
    intro i
    have he : (q.val.weight i).natAbs ≤ cost q.val.weights := by
      rw [show q.val.weight i = q.val.weights (i.castAdd 5) by
        rw [Pairs.weights,Fin.append_left]]
      exact single_le_sum (f:=fun i => (q.val.weights i).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ _)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast he.trans q.property.short
  let f := fun q : Words F₀ n => (q.val.plus,q.val.minus,(⟨_,hw q⟩ : ↥(Capacity.offsets 5 n)))
  apply Finite.of_injective f
  rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨x,y,z⟩,h'⟩ e
  obtain ⟨rfl,rfl,rfl⟩ : a=x ∧ b=y ∧ c=z := by simpa [f,Subtype.ext_iff] using e
  rfl

theorem every_axis {q : Pairs p} (h : Legal F₀ g' q) (i : Fin 3) :
    ∃ P₀ : Packet M (g'+e) k, P₀.Realizes i q := by
  fin_cases i
  · exact generate120 F₀ h
  · exact generate021 F₀ h
  exact generate012 F₀ h

def Complete (F₀ : Fresh M X' m' K' C') (g' : ℕ) (P₀ : Packet M (g'+e) k) :=
  P₀.Formal ∧ ∀ i q, Legal F₀ g' q → P₀.Realizes i q

theorem complete (g' : ℕ) : ∃ P₀, Complete F₀ g' P₀ := by
  let _ := words_finite F₀ g'
  let _ := Fintype.ofFinite (Words F₀ g')
  choose family hf using fun z : Fin 3 × Words F₀ g' => every_axis F₀ z.2.property z.1
  let P₁ := union family
  let P₂ := kernelPacket M k (g'+e)
  refine ⟨pair P₁ P₂,?_,?_⟩
  · intro y z u hz
    obtain ⟨s,hs,h⟩ := all_formal (M:=M) k (g'+e) y z u hz
    exact ⟨s,right hs,h⟩
  intro i q hq
  let a : Fin 3 × Words F₀ g' := (i,⟨q,hq⟩)
  exact (hf a).mono (fun s hs => left (mem_union (fam:=family) a hs))

#print axioms complete
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
