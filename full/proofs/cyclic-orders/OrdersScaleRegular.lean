import OrdersScaleCells
import OrdersHistoricalColor

/-! Put both coordinates in a stable region and one Freiman
colour class on each axis. The same cut works for all
measurements and all subsequent subsets. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
open Rectify (Long Admissible)
open Chart (Data marked)
variable [NeZero p] {K C v : ℕ} {Z : ZMod p → Vec r}
  {π : Vec d →+ G} {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
  {F : ZMod p → Coeff r →+ G} {U : ZMod p → Coeff r → G}
  {L : ℝ} (A : Data n K C Z)
open NearFour (Freiman Separate StableGrid)

structure Nice (Z : ZMod p → Vec r) (n : ℕ) (P : ZMod p × ZMod p → Prop) : Prop where
  regular : ∀ s, Freiman (fun t => P (s,t)) Z
  row : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
    ‖z‖ ≤ eps n → Z t-Z t'=z
  col : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (s-s') z →
    ‖z‖ ≤ eps n → Z s-Z s'=z

theorem nice (hz : Lifts n Z) (hst : StableGrid n Z) (hp : eps v ≤ pr P) :
    ∃ T, (∀ z, T z → P z) ∧ eps (v+8*n+8) ≤ pr T ∧ Nice Z n T := by
  obtain ⟨S,U,hS,hU,h⟩ := Chart.marked_pair hz hst hp
  obtain ⟨f,hf⟩ := NearFour.Exact.freiman_color hz
  obtain ⟨i,hi⟩ := Ordered.freeze_tag (j:=2*n+4) (fun z => f z.1) h
  obtain ⟨j,hj⟩ := Ordered.freeze_tag (j:=2*n+4) (fun z => f z.2) hi
  rw [show v+4*n+(2*n+4)+(2*n+4)=v+8*n+8 by omega] at hj
  refine ⟨_,fun z e => e.2.2.1,hj,⟨?_,?_,?_⟩⟩
  · intro s
    exact Response.smaller (hf j) (fun _ e => e.1)
  · exact fun _ _ e _ _ e' => hU _ e.2.2.2.2 _ e'.2.2.2.2
  exact fun _ _ e _ _ e' => hS _ e.2.2.2.1 _ e'.2.2.2.1

theorem Nice.fine (h : Nice Z n P) (s : ZMod p) :
    Freiman (fun t => P (s,t)) A.fine := by
  intro a b c d ha hb hc hd he
  have hh := h.regular s a b c d ha hb hc hd he
  have h₀ := congrArg (NearFour.ShortGrid.mask A.axis C A.dual) hh
  rw [map_add,map_add] at h₀
  funext i
  apply Int.cast_injective (α:=ℝ)
  rw [Pi.add_apply,Pi.add_apply,Int.cast_add,Int.cast_add]
  simpa only [Pi.add_apply,← A.parts.readout,Chart.Data.fine] using congrFun h₀ i

#print axioms nice
end Cyclic.Orders.Joint.Scale
end
