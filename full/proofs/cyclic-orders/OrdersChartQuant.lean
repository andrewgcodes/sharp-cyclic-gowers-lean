import OrdersChartErrors

/-! Quantitative comparison for a prescribed popular set of
rows, with their common-neighbour and stability bounds. -/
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
variable {w v : ℕ}
variable (A : Data n (laterBase w) C Z)
open Catalogue (width count rate_width)

set_option maxHeartbeats 3200000 in
theorem comparison (hw : v+2 ≤ w) (hd : r ≤ 2^w)
    (hC : (laterBase w)^7 ≤ C) (hr : 1000*r ≤ laterBase w) (hn : 2^n ≤ laterBase w)
    (h : represents π m A.fine A.coarse P f F Y U V)
    (hrf : ∀ s, A.coarse (ref (A.coarse s)) = A.coarse s)
    (hs : ∀ s, D s → ∀ t, Both P A.coarse ref s t → ∀ t', Both P A.coarse ref s t' →
      ∀ z, Realizes Z (t-t') z → ‖z‖ ≤ eps n → Z t-Z t' = z)
    (hx : marked Z n D)
    (hp : eps v ≤ pr D)
    (hdeg : ∀ s, D s → eps v ≤ pr (Both P A.coarse ref s))
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Long π L) (hL : 2^(2000000*w+m+100) ≤ L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(1040706*w+12) ∧
    ∃ a : Coeff r →+ (Fin r → G), ∃ b : Coeff r → Fin r → G,
      eps (1040746*w+13) ≤ pr (fun s => D s ∧
        Close (bundle π A.weight) (2^(1500000*w+m+50))
          (q • A.pack (F s) - (a (A.fine s) + b (A.coarse s)))) := by
  obtain ⟨hB,hM,hM',hQ,hQ'⟩ := later_scale (show 2 ≤ w by omega)
  let _ := Catalogue.large_count w
  have hK : 2 ≤ laterBase w := by unfold laterBase; exact Nat.le_self_pow (by omega) _
  have hh (s) (he : D s) : 2*rate (width w) ≤ pr (Both P A.coarse ref s) := by
    rw [rate_width]
    linarith only [input hw (hdeg _ he),eps_pos w]
  obtain ⟨q,hq,hq',a,b,h₀⟩ := A.coefficients hK hC hr hB hM hM' hn h hrf hs hx hh
    (count w) hdiv hl (gap_size hL) (eps_pos _).le (success_at hw hp)
    hQ hQ' (base_small w) (final_precision hd hL)
  rw [box_exp] at hq'
  refine ⟨q,hq,hq',a,b,(common_mass h₀).trans (Cube.pr_mono ?_)⟩
  exact fun _ hs => ⟨hs.1,hs.2.mono (final_error hd m).le⟩

#print axioms comparison
end Data
end Cyclic.Orders.Joint.Chart
end
