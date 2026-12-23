import OrdersChartReturn

/-! Start with the two equations on a sparse pair set. Keep
both on the same set as the comparison of the first slopes.
Changing the radii for interpolation leaves all ordinary
coordinates unchanged. -/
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
variable {w v : ℕ}

def Compared (π : E →+ G) (m v w : ℕ) (f : ZMod p → ZMod p → G)
    (Z : ZMod p → Vec r) (T : Data n (laterBase w) C Z) (E₀ : ZMod p × ZMod p → Prop) :=
  ∃ P : ZMod p × ZMod p → Prop, (∀ z, P z → E₀ z) ∧
    eps (1040746*w+13+(2*(v+4*n)+1)) ≤ pr P ∧
    ∃ F Y : ZMod p → Coeff r →+ G, ∃ U V : ZMod p → Coeff r → G,
    represents π m T.fine T.coarse P f F Y U V ∧
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(1040706*w+12) ∧
    ∃ a : Coeff r →+ (Fin r → G), ∃ b : Coeff r → Fin r → G,
      ∀ s t, P (s,t) → Close (bundle π T.weight) (2^(1500000*w+m+50))
        (q • T.pack (F s) - (a (T.fine s) + b (T.coarse s)))

theorem linked (hz : Lifts n Z) (hst : StableGrid n Z)
    (hC : (laterBase w)^7 ≤ C) (hw : 2*(v+4*n)+3 ≤ w)
    (h : Plane.fit π m A.fine A.coarse f P) (hp : eps v ≤ pr P)
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Long π L) (hL : 2^(2000000*w+m+100) ≤ L) :
    ∃ T : Data n (laterBase w) C Z,
      T.fine = A.fine ∧ T.coarse = A.coarse ∧ Compared π m v w f Z T P := by
  have hK : 2 ≤ laterBase w := Nat.le_self_pow (by omega : 94*w ≠ 0) _
  have hn : 2^n ≤ laterBase w := Nat.pow_le_pow_right (by decide) (by omega : n ≤ 94*w)
  let T := A.later hK hC hn hz
  obtain ⟨F,U,Y,V,h₁⟩ := h
  have hr : represents π m T.fine T.coarse P f F Y U V := h₁
  obtain ⟨q,hq,hq',a,b,E₁,hs,hp',he⟩ := T.common_model hz hst hC hw hr hp hdiv hl hL
  exact ⟨T,rfl,rfl,E₁,hs,hp',F,Y,U,V,fun s t h' => hr s t (hs _ h'),q,hq,hq',a,b,he⟩

#print axioms linked
end Data
end Cyclic.Orders.Joint.Chart
end
