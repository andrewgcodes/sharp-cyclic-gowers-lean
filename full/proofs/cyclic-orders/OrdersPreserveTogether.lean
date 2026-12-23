import OrdersPreserveMultiply

/-! The two transverse comparisons use one slope on the
removed axis. The second takes place on the first retained
set, then all output equations receive the common multiplier. -/
noncomputable section
namespace Cyclic.Orders.Joint.Preserve
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts StableGrid)
open NearFour.ShortGrid (Coeff)
open NearFour.Metric (Close)
open Joint.Scale (Row Coarse remove swapSet enlarge enlargeCost residualCost secondCost)
open Joint.Chart (Data)
open Joint.Chart.Data (laterBase)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m K C v w : ℕ} [NeZero p] {Z : ZMod p → Vec r}
    {G : Type} [AddCommGroup G] {π : Vec d →+ G} {L : ℝ}
    {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
    {F Y : ZMod p → Coeff r →+ G} {U V : ZMod p → Coeff r → G}
    (A : Data n K C Z) {frozen : Prop}

open Response (Point)
open Response.Return.Anchored.Plan.Packet (location point locate)
open Response.TripleSlope (entry companion Law)
open Response.Refine (Frame Good)
variable {i j l : Fin 3} {D : Point (ZMod p) → Prop} {g : Point (ZMod p) → G}
    (T : Frame p i j l)

variable {B : ZMod p × ZMod p → Coeff r →+ G}
  {b : ZMod p × ZMod p → Coeff r → G} {S : Finset (Fin 3)} {w' : ℕ}

def Laws (π : Vec d →+ G) (m : ℕ) (D : Point (ZMod p) → Prop)
    (A : Data n K C Z) (g : Point (ZMod p) → G) (S : Finset (Fin 3)) :=
  ∀ i, GoodAt π m D A g i (i ∈ S)

def bound (w w' v n m : ℕ) :=
  max (den w + den w' + (m+1)) (max (den w' + errorCost w (v+1) n m)
    (den w + errorCost w' (loss v w n+1) n m))

variable {A}

set_option maxHeartbeats 4400000 in
theorem together (T : Frame p i j l) (T' : Frame p i l j)
    (hz : Lifts n Z) (hst : StableGrid n Z) (_hS : i ∉ S)
    (hC : (laterBase w)^7 ≤ C) (hw : 2*(v+1+4*n)+3 ≤ w)
    (hC' : (laterBase w')^7 ≤ C) (hw' : 2*(loss v w n+1+4*n)+3 ≤ w')
    (h₀ : Given π m D A g i B b) (h₁ : Laws π m D A g S)
    (hp : eps v ≤ pr D) (hs : Good Z n D i)
    (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Rectify.Long π L) (hL : 2^(2000000*w+m+100) ≤ L)
    (hL' : 2^(2000000*w'+m+100) ≤ L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(den w + den w') ∧ ∃ X : Point (ZMod p) → Prop,
      (∀ z, X z → D z) ∧ eps (loss (loss v w n) w' n) ≤ pr X ∧
      Laws π (bound w w' v n m) X A (fun z => q • removeSlope A g i B z) (insert i S) := by
  obtain ⟨q,hq,hq',D₁,hD,hp₁,he⟩ := opposite A T hz hst hC hw h₀ (h₁ j) hp hs hdiv hl hL
  obtain ⟨s,hs₀,hs₁,D₂,hE,hp₂,he'⟩ := opposite A T' hz hst hC' hw'
    (h₀.restrict hD) ((h₁ l).restrict hD) hp₁ (hs.restrict hD) hdiv hl hL'
  have hX := fun z h => hD z (hE z h)
  have hq₀ : q*s ≤ 2^(den w+den w') := (Nat.mul_le_mul hq' hs₁).trans_eq (pow_add ..).symm
  refine ⟨q*s,Nat.mul_pos hq hs₀,hq₀,D₂,hX,hp₂,?_⟩
  intro k
  rcases (T.panel 0).total k with hk|hk|hk <;> subst k
  · rw [GoodAt,if_pos (mem_insert_self _ _)]
    exact (fixed_after A h₀).multiply hX hq₀ (le_max_left _ _)
  · have hji := (T.panel 0).distinct.1.symm
    rw [mem_insert,or_iff_right hji,mul_comm q s]
    simpa only [mul_smul] using he.multiply hE hs₁
      ((le_max_left _ _).trans (le_max_right _ _) : den w'+errorCost w (v+1) n m ≤ bound w w' v n m)
  have hli := (T.panel 0).distinct.2.2.symm
  rw [mem_insert,or_iff_right hli]
  simpa only [mul_smul] using he'.multiply (fun _ => id) hq'
    ((le_max_right _ _).trans (le_max_right _ _) : den w+errorCost w' (loss v w n+1) n m ≤
      bound w w' v n m)

#print axioms together
end Cyclic.Orders.Joint.Preserve
end
