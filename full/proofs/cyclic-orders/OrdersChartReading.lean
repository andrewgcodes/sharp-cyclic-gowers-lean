import OrdersChartIncrement

/-! The choices for a displacement are fixed across all rows.
Only the index may vary on the common-neighbour sets. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open Rectify (Within Long Admissible)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Scale (columns evaluate bundle)
open Cyclic.Orders.Joint.Plane (Both represents slant diff)
open Catalogue (Edge Pair Index rate)
open Cube (pr)
variable [NeZero p] {Z : ZMod p → Vec r}
    {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {D : ZMod p → Prop} {J m : ℕ}
    {P : ZMod p × ZMod p → Prop} {f : ZMod p → ZMod p → G}
    {U V : ZMod p → Coeff r → G}
    {F Y : ZMod p → Coeff r →+ G} {ref : Coeff r → ZMod p}

namespace Data
variable (A : Data n K C Z)

theorem reading (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K) (hB : B+1 ≤ K)
    (hn : 2^n ≤ K) (h : represents π m A.fine A.coarse P f F Y U V)
    (hrf : ∀ s, A.coarse (ref (A.coarse s)) = A.coarse s)
    (hs : ∀ s, D s → ∀ t, Both P A.coarse ref s t → ∀ t', Both P A.coarse ref s t' →
      ∀ z, Realizes Z (t-t') z → ‖z‖ ≤ eps n → Z t-Z t' = z)
    (hd : ∀ s, D s → 2*rate B ≤ pr (Both P A.coarse ref s))
    (J : ℕ) [NeZero J] (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g) :
    ∃ T : Comparison.Reading π (B+1) (2^(m+3)) (1/(1+J*rate B)) (Index B J)
      D (Within (shifts K C A.axis)) (A.read ref)
      (fun s => (slant A.coarse ref F s).comp A.trim), T.group = A.projector.range := by
  have hg := grid hK hC hr hB A.pos hn A.step A.graph_lift hs
  obtain ⟨T⟩ := Catalogue.table J A.clock hg (fun _ _ => (0:G)) hd hdiv
  choose W hW using fun w i =>
    Joint.Scale.divide (J:=Fin r) hdiv
      (A.pack (Y (T.choices w i).head-Y (T.choices w i).tail))
      _ (T.choices w i).pos
  refine ⟨⟨fun w i => A.trimVec (W w i), A.projector.range,
    fun w i => ⟨W w i,rfl⟩,T.pick,T.good,T.loss,?_⟩,rfl⟩
  intro w hw s h₁ h₂
  exact A.candidate h hrf _ (T.active w hw s h₁ h₂) (T.step w hw s h₁ h₂)
    _ (hW w (T.pick s w))

#print axioms reading
end Data
end Cyclic.Orders.Joint.Chart
end
