import OrdersRadixBlockProfile

/-! Keep the actual progression given by the successful sampling
event. Replace all sample comparisons by spatial comparisons on its
measured models without restricting that event any further. -/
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
open Cube (pr)
variable {H : Fin r → Table p n} {D : Point (ZMod p) → Prop}


def SpatialRows [NeZero p] [Fact (Nat.Prime P)] (H : Fin r → Table p n)
    (axis : Fin r → Fin 3) (M : Measurements p P (fun i => (H i).width)) (a U B j : ℕ)
    (z : Seed P) (S : Point (ZMod p) → Prop) :=
  ∃ R : M.Blocks a U B n j z, Accounted R ∧
    ∀ s t, S s → S t → M.names a n j axis z s = M.names a n j axis z t →
      BlocksNear R axis s t → RowsClose H axis s t

theorem spatial_rows [NeZero p] [Fact (Nat.Prime P)]
    {M : Measurements p P (fun i => (H i).width)}
    {S : Point (ZMod p) → Prop}
    (hv : M.Valid a n axis (fun i => (H i).targets) E)
    (hn : 1 ≤ n) (hb : 1 ≤ B) (hT : sampleLength a r n j ≤ 2^(B*n))
    (hw : (∑ i, (H i).width) ≤ U*n^2)
    (hs : ∀ s t, S s → S t → M.names a n j axis z s = M.names a n j axis z t →
      (∀ u, M.close a n j axis z s t u) → RowsClose H axis s t) :
    SpatialRows H axis M a U B j z S := by
  obtain ⟨R⟩ := hv.blocks hn hb hT hw z
  refine ⟨R,blocks_accounted R,?_⟩
  intro s t h₁ h₂ he hd
  exact hs s t h₁ h₂ he (samples_of_near hn hd)

#print axioms spatial_rows

end Cyclic.Orders.Joint.Radix
end
