import OrdersRadixLivePair

/-! For affine displacements, transport the entire group of a pair
block before the live slope or the period is specified. Every sample
uses one observation on this same model. -/
noncomputable section
namespace Cyclic.Orders.Joint.Radix
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
open Nil (Vec Model)
open ArrayLift (IntegerLaw SignedAxes Layer profile JointPoly JointFamily Sample jointGrading)
open Response (Point)
open Sharp (eps)
open Cube (pr)
open NearFour.Sweep (Seed)
variable {p P a r U C B n j : ℕ} {axis : Fin r → Fin 3} {width : Fin r → ℕ}
  {M : Measurements p P width} {z : Seed P} {H : Fin r → Table p n}
  {D E S : Point (ZMod p) → Prop}
open ArrayLift (Depth Filtered fullGrading)
variable {N m : ℕ} {F : PairFamily p U C n axis} {v : ZMod N →+ Point (ZMod p)}
  {i : Fin r} {l : Fin (U*n)}
open ArrayLift (layerCost chainRate periodic_array Transport Observes)
variable {A : ℕ} {t : Sample m → Vec 3}


structure PeriodicBlock (F : PairFamily p U C n axis) (A : ℕ) (t : Sample m → Vec 3)
    (i : Fin r) (l : Fin (U*n)) where
  dim : ℕ
  size : dim ≤ layerCost 3 (C+A)*n^2
  model : Model dim
  step : model.step = 3
  realized : model.Realized
  rationality : model.Rationality 1
  height : model.PresentationHeight 1
  integer : IntegerLaw model
  signed : SignedAxes model
  layers : profile model.w 3 (layerCost 3 (C+A)) n
  embed : Vec (F.dim i l) → Vec dim
  read : Sample m → Vec dim → Vec (F.dim i l)
  transport : Transport (F.model i l) model embed
  observes : ArrayLift.Observes (F.model i l) model (fun u => F.point i l (t u))
    embed read n (chainRate 3 (C+A))

theorem PairFamily.periodicBlock (F : PairFamily p U C n axis) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (ht : ∀ h, Depth 0 1 (fun u => t u h)) (i : Fin r) (l : Fin (U*n)) :
    Nonempty (PeriodicBlock F A t i l) := by
  have h := F.step i l
  have hp : profile (F.model i l).w (F.model i l).step (C+A) n := by
    rw [h]
    exact (F.layers i l).enlarge (Nat.le_add_right ..) le_rfl
  have hm' : m ≤ (C+A)*n := hm.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  have hc := periodic_array (F.integer i l) (F.signed i l) (F.filtered ht i l) hp
    (by rw [h]; decide) hn hm'
  rw [h] at hc
  obtain ⟨e,he,G,hg,hr,h₁,h₂,hi,hs,hl,φ,R,hφ,hR⟩ := hc
  exact ⟨⟨e,he,G,hg,hr,h₁,h₂,hi,hs,hl,φ,R,hφ,hR⟩⟩

#print axioms PairFamily.periodicBlock

end Cyclic.Orders.Joint.Radix
end
