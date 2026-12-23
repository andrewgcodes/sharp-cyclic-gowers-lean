import OrdersBothMultiple

/-! Keep the scaled pair estimate for later use. Also
evaluate it in the original group so that all subsequent
steps can use the actual line discrepancies. -/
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

variable {U W} {c₀ N₀ : ℕ}

lemma inherited (hh : Pass U W D₀ S i n₀ s₀ h B₀)
    {T₀ : Point (ZMod p) → Prop} (ht : ∀ x, T₀ x → D₀ x)
    {q : ℕ} (hq : q ≤ 2^v₀)
    (hK : 2 ≤ K') (hC : K'^7 ≤ C')
    (he : Chosen (bundle (step U.B W) F₀.basis.weight) m₀ T₀ i
      (fun x y => q • F₀.basis.pack (B₀ i (x,y))))
    (hb : (d:ℝ)*(((((K'^2)^10):ℕ):ℝ)*2^m₀) ≤ 2^N₀) :
    ∀ j ∈ insert i S, Inside (step U.B W) (max (v₀+s₀) N₀) T₀
      (subtracting F₀ (q • B₀) j) := by
  intro j hj
  rcases mem_insert.mp hj with hji|hj
  · subst j
    have he' : Chosen (bundle (step U.B W) F₀.basis.weight) m₀ T₀ i
        (Refine.column F₀.basis ((q • B₀) i)) := by
      rwa [show Refine.column F₀.basis ((q • B₀) i) = _ from
        funext fun x => funext fun y => packed_multiple F₀.basis q B₀ i x y]
    have ha := Refine.internal F₀.basis hK hC he' ((hh.good i).restrict ht) hb
    intro k x y u hu
    exact (ha k x y u hu).mono (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  have ha := (hh.prior j hj).mono ht hq
  rw [show subtracting F₀ (q • B₀) j = (fun x => q • subtracting F₀ B₀ j x) from
    funext (apply_multiple _ _ _)]
  intro k x y u hu
  exact (ha k x y u hu).mono (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))

#print axioms inherited
end Packet
end Plan
end Return.Anchored
end Cyclic.Orders.Joint.Response
end
