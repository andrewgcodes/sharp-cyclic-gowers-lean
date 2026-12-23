import OrdersChartCompare

/-! One common model fits the rowwise readings. All input
errors are measured at the full scale of the coordinate being
tested. -/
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
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {D : ZMod p → Prop} {J m : ℕ}
    {P : ZMod p × ZMod p → Prop} {f : ZMod p → ZMod p → G}
    {U V : ZMod p → Coeff r → G}
    {F Y : ZMod p → Coeff r →+ G} {ref : Coeff r → ZMod p}

namespace Data
variable (A : Data n K C Z)
open Rectify (Sample base)
open Catalogue (narrow)

variable {α : ℝ} {M : ℕ}

lemma price_nn {R : ℝ} (h : 0 ≤ R) (N : ℕ) (J : Type) [Fintype J] :
    0 ≤ Gradient.price J N R := by
  have hh : 0 ≤ Gradient.triple N R := by
    unfold Gradient.triple Gradient.twice
    positivity
  have he : 0 ≤ Gradient.err N R := by
    rw [Catalogue.error_eq]
    positivity
  unfold Gradient.price
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hh) (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (sq_nonneg _) (Rectify.loss_nn _ (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg _) _) he))))

set_option maxHeartbeats 1600000 in
theorem averaged (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K) (hB : B+1 ≤ K)
    (hM : 1 ≤ M) (hM' : M+1 ≤ K) (hn : 2^n ≤ K)
    (h : represents π m A.fine A.coarse P f F Y U V)
    (hrf : ∀ s, A.coarse (ref (A.coarse s)) = A.coarse s)
    (hs : ∀ s, D s → ∀ t, Both P A.coarse ref s t → ∀ t', Both P A.coarse ref s t' →
      ∀ z, Realizes Z (t-t') z → ‖z‖ ≤ eps n → Z t-Z t' = z)
    (hx : marked Z n D)
    (hd : ∀ s, D s → 2*rate B ≤ pr (Both P A.coarse ref s))
    (J : ℕ) [NeZero J] (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Long π L) (he : Enough M (B+1) (2^(m+3)) L)
    (hp : 0 ≤ α) (ha : success B J M (pr D) α) :
    ∃ g : Coeff r →+ (Fin r → G), α^2/2 ≤ pr (fun s => D s ∧
      α^2/2 ≤ pr (fun z : Sample (narrow (shifts K C A.axis)) =>
        Admissible π (size (B+1) M) (tolerance r K (B+1) M (2^(m+3)))
        (slant A.coarse ref F s (A.trim (base z)) - A.read ref s (g (base z))))) := by
  obtain ⟨T,hg⟩ := A.reading hK hC hr hB hn h hrf hs hd J hdiv
  have hh := A.detects hK hC hr hM' hM hn hx ref hl he.1 he.2.1 he.2.2.1
    (show 1 ≤ Gradient.three (B+1) by unfold Gradient.three;exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [← hg] at hh
  have h₁ := A.weight_pos hK hC
  have h₂ := Joint.Scale.long hl h₁
  have h₃ := price_nn he.2.2.2.2 (mult (B+1) M) (Fin r)
  have hu := T.box hh (by positivity) (Joint.Scale.divide hdiv) h₂ he.2.2.2.1
    (fun _ h s _ => Joint.Scale.apply_admissible h₁ h₃
      (A.difference_le s (ref (A.coarse s))) h) hp ha
  have e : (fun a b : Fin r => Classical.propDecidable (a=b)) = instDecidableEqFin r :=
    Subsingleton.elim _ _
  rw [Fintype.card_fin,e] at hu
  exact hu

#print axioms averaged
end Data
end Cyclic.Orders.Joint.Chart
end
