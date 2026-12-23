import OrdersChartMargin

/-! One coefficient vector, with one order across all its
entries, from a translated box test. -/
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
open Catalogue (narrow)
open Rectify (Sample base)
variable {M : ℕ}

def boxOrder (M J : ℕ) := ((M*M)*J)^3
def boxPrice (M J r : ℕ) (R : ℝ) := ((((M*M)*J:ℕ):ℝ)^3*(M*R+M*R))*(2*divisor r J)

theorem box_estimate (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hJ : 1 ≤ J) (hk : J+1 ≤ K)
    (h : Long π L) (hR : 0 ≤ R) (hM : 1 ≤ M)
    (hL : (((M*M)*J:ℕ):ℝ)^4*(4*(M*R+M*R)) ≤ L)
    (hD : 3*((((M*M)*J:ℕ):ℝ)^3*(M*R+M*R)) ≤ L)
    (g : Coeff r →+ G)
    (hs : 3*rate J ≤ pr (fun z : Sample (narrow (shifts K C A.axis)) =>
      Admissible π M R (g (base z)))) :
    Admissible (bundle π A.weight) (boxOrder M J) (boxPrice M J r R) (columns g) := by
  obtain ⟨q,hq,hq',he⟩ := Rectify.interpolate h hR hJ hM (A.margin_bound J) hL hD g 0
    (by
      have e : (fun a b : Fin r => Classical.propDecidable (a=b)) = instDecidableEqFin r :=
        Subsingleton.elim _ _
      rw [e]
      simpa only [sub_zero] using hs)
  refine ⟨q,hq,hq',(Joint.Scale.entries (A.weight_pos hK hC)
    (by unfold boxPrice;positivity)).mpr ?_⟩
  intro i
  have hp := A.weight_pos hK hC i
  obtain ⟨hi,hb⟩ := A.margin_large hK hC hr hJ hk i
  apply (he i hi).mono
  rw [boxPrice,div_le_div_iff₀ (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hp)]
  have h₁ : (A.weight i:ℝ) ≤ 2*divisor r J*(inner (A.margin J) i:ℝ) := by exact_mod_cast hb
  rw [mul_assoc _ (2*(divisor r J:ℝ))]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

#print axioms box_estimate
end Data
end Cyclic.Orders.Joint.Chart
end
