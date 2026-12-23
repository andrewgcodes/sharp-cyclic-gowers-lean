import OrdersBothProjected

/-! Multiply all previous expressions at once, including
the measured scalar and the additive intercepts. -/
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
open NearFour.Slope (alt4 Quad)
open NearFour.Anchor (realZ)
open Joint.Response.Alternating (Killed)
open TripleSlope (entry companion)

variable {i j l : Fin 3}

variable {F₀} {z x₀ x₁ : ZMod p} {q : Point (ZMod p)}
   {X₀ : ZMod p → ZMod p → Point (ZMod p)}
   (H₀ : Panel i j l z X₀)
variable {S : Axes} {a R₀ : ℕ} {P₀ : Packet M (g'+e) k}
    (U : Padded.Model (Piece.mixed F₀ P₀.letter) (fun i => (P₀.letter i).sym.out) a R₀)
    (W : Submodule ℝ (Vec U.d))

open Contrast (along)
open Joint.Scale (AffineAt bundle)
open Refine (Good Frame)
variable {D₀ : Point (ZMod p) → Prop} {B₀ : Slopes p d (Space U.B W)}

open Refine (Inside Chosen Obtain)
variable {s₀ n₀ b₀ v₀ m₀ : ℕ}

variable {U W}

theorem apply_multiple (q : ℕ) (B₀ : Slopes p d G)
    (i : Fin 3) (x : Point (ZMod p)) :
    subtracting F₀ (q • B₀) i x = q • subtracting F₀ B₀ i x := by
  rw [subtracting,subtracting,Pi.smul_apply,Pi.smul_apply,AddMonoidHom.smul_apply]

theorem state_multiple (q n : ℕ) (B₀ : Slopes p d (Space U.B W))
    (S : Axes) (x : Point (ZMod p)) :
    state U W (q*n) S (q • B₀) x = q • state U W n S B₀ x := by
  have hsub (a b : Space U.B W) : q • (a-b) = q • a - q • b := smul_sub q a b
  have hsum (v : Fin 3 → Space U.B W) : q • (∑ i ∈ S, v i) = ∑ i ∈ S, q • v i :=
    Finset.smul_sum ..
  have hmul (v : Space U.B W) : (q*n) • v = q • n • v := mul_smul q n v
  rw [state,state,hsub,hsum,raw,raw,hmul]
  exact congrArg (_ - ·) (sum_congr rfl fun j _ => apply_multiple _ _ _ _)

lemma packed_multiple (A : Joint.Chart.Data m' K' C' X') (q : ℕ)
    (B₀ : Slopes p d G) (i : Fin 3) (x y : ZMod p) :
    Refine.column A ((q • B₀) i) x y = q • A.pack (B₀ i (x,y)) := by
  funext j
  simp only [Refine.column,Joint.Chart.Data.pack,Joint.Scale.columns,
    Pi.smul_apply,AddMonoidHom.comp_apply,AddMonoidHom.smul_apply]

lemma variation_multiple (hv : ConstantOn U W (step U.B W) h i F₀.basis.coarse
    (state U W n₀ (insert i S) B₀) D₀)
    {T₀ : Point (ZMod p) → Prop} (ht : ∀ x, T₀ x → D₀ x)
    {q : ℕ} (hq : q ≤ 2^v₀) :
    ConstantOn U W (step U.B W) (v₀+h) i F₀.basis.coarse
      (state U W (q*n₀) (insert i S) (q • B₀)) T₀ := by
  intro x y hx hy hc hd
  have hsub (a b : Space U.B W) : q • (a-b) = q • a - q • b := smul_sub q a b
  rw [state_multiple,state_multiple,← hsub,pow_add]
  exact ((hv x y (ht _ hx) (ht _ hy) hc hd).nsmul q).mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity))

#print axioms state_multiple
#print axioms variation_multiple
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
