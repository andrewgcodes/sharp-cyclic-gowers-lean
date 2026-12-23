import OrdersChartRow

/-! A single additive model in the opposite fine coordinates,
with small error in the scaled slope metric on a positive set
of first coordinates. -/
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
variable {α : ℝ} {M Q : ℕ}

def Precision (M Q : ℕ) (R L : ℝ) :=
  0 ≤ R ∧ 1 ≤ M ∧ (((M*M)*Q:ℕ):ℝ)^4*(4*(M*R+M*R)) ≤ L ∧
    3*((((M*M)*Q:ℕ):ℝ)^3*(M*R+M*R)) ≤ L

set_option maxHeartbeats 2000000 in
theorem coefficients (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K) (hB : B+1 ≤ K)
    (hM : 1 ≤ M) (hM' : M+1 ≤ K) (hn : 2^n ≤ K)
    (h : represents π m A.fine A.coarse P f F Y U V)
    (hrf : ∀ s, A.coarse (ref (A.coarse s)) = A.coarse s)
    (hs : ∀ s, D s → ∀ t, Both P A.coarse ref s t → ∀ t', Both P A.coarse ref s t' →
      ∀ z, Realizes Z (t-t') z → ‖z‖ ≤ eps n → Z t-Z t' = z)
    (hx : marked Z n D)
    (hd : ∀ s, D s → 2*rate B ≤ pr (Both P A.coarse ref s))
    (J : ℕ) [NeZero J] (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Long π L) (he : Enough M (B+1) (2^(m+3)) L)
    (hp : 0 ≤ α) (ha : success B J M (pr D) α)
    (hQ : 1 ≤ Q) (hQ' : Q+1 ≤ K) (hα : 3*rate Q ≤ α^2/2)
    (hc : Precision (size (B+1) M) Q (tolerance r K (B+1) M (2^(m+3))) L) :
    let H := boxOrder (size (B+1) M) Q
    let e := boxPrice (size (B+1) M) Q r (tolerance r K (B+1) M (2^(m+3)))
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ H ∧
    ∃ a : Coeff r →+ (Fin r → G), ∃ b : Coeff r → Fin r → G,
      α^2/2 ≤ (H:ℝ) * pr (fun s => D s ∧ Close (bundle π A.weight) e
        (q • A.pack (F s) - (a (A.fine s) + b (A.coarse s)))) := by
  obtain ⟨g,hg⟩ := A.averaged hK hC hr hB hM hM' hn h hrf hs hx hd J hdiv hl he hp ha
  exact A.choose_scale (F:=F) (ref:=ref) g hK hC hr hQ hQ' hl hc.1 hc.2.1
    hc.2.2.1 hc.2.2.2 hα hg

#print axioms coefficients
end Data
end Cyclic.Orders.Joint.Chart
end
