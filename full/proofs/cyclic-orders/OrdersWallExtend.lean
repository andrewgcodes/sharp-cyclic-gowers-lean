import OrdersFoldFifth

/-! Lift the three integral blocks into their real vector
space and extend each readout by its actual values on units. -/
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
open NearFour.Anchor (realZ)
open NearFour.Slope (Rep read)
open Joint.Drift (project)
variable {δ : Fin 3 → ℕ} {a R₀ : ℕ}

abbrev Float (d : ℕ) (δ : Fin 3 → ℕ) :=
  ∀ i, Fin (1+d+d) → Vec (δ i)

def cast (y : Mixed d δ) : Float d δ :=
  fun i j => realZ (y i j)

def unit (δ : Fin 3 → ℕ) (i : Fin 3) (j : Fin (1+d+d)) (k : Fin (δ i)) : Mixed d δ :=
  Pi.single i (Pi.single j (Pi.single k 1))

def extend (L : Mixed d δ →+ ℝ) : Float d δ →ₗ[ℝ] ℝ where
  toFun y := ∑ i, ∑ j, ∑ k, y i j k * L (unit δ i j k)
  map_add' x y := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,mul_assoc]

lemma singles {ι κ : Type} {W : ι → Type} [∀ i, AddCommGroup (W i)]
    [DecidableEq ι] (i : ι) (S : Finset κ) (f : κ → W i) :
    (∑ j ∈ S, Pi.single i (f j)) = (Pi.single i (∑ j ∈ S, f j) : ∀ i, W i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih => rw [sum_insert hj,sum_insert hj,ih,Pi.single_add]

lemma expand (y : Mixed d δ) :
    (∑ i, ∑ j, ∑ k, y i j k • unit δ i j k) = y := by
  simp only [unit,← Pi.single_smul,smul_eq_mul,mul_one,singles,Finset.univ_sum_single]

lemma extend_cast (L : Mixed d δ →+ ℝ) (y : Mixed d δ) : extend L (cast y) = L y := by
  conv_rhs => rw [← expand y]
  simp only [extend,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_zsmul]
  simp only [zsmul_eq_mul]
  rfl

#print axioms extend_cast
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
