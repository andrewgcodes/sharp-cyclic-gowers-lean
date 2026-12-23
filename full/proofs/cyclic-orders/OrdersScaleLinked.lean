import OrdersScaleAssembly
import OrdersChartLinked

/-! Use the common model on a measured pair. A single Freiman
colour is chosen before invoking either lifting theorem. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
open Rectify (Long Admissible)
open Chart (Data marked)
variable [NeZero p] {K C v : ℕ} {Z : ZMod p → Vec r}
  {π : Vec d →+ G} {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
  {F : ZMod p → Coeff r →+ G} {U : ZMod p → Coeff r → G}
  {L : ℝ} (A : Data n K C Z)
open NearFour (Separate StableGrid)
variable {b c w h z : ℕ}

def paired (v n w : ℕ) := 1040746*w+13+(2*(v+4*n)+1)+8*n+8

def pairCost (w : ℕ) := 1040706*w+12

def pairError (w m : ℕ) := 1500000*w+m+50

def density (v b c : ℕ) := 4*(4*(2*remaining (remaining v b) c+1))

set_option maxHeartbeats 3000000 in
theorem linked (T : Data n (Chart.Data.laterBase w) C Z)
    (cover : V →+ G) (hc : Function.Surjective cover)
    (hb : Budget p r d n C m (paired v n w) (94*w) (pairCost w) (pairError w m) b c h z L)
    (hz : Lifts n Z) (hst : StableGrid n Z)
    (hf : Separate P f) (hl : Long π L)
    (he : Chart.Data.Compared π m v w f Z T P) :
    Nonempty (Decomposition π cover T.fine T.coarse P f
      (density (paired v n w) b c) b c h z) := by
  obtain ⟨E₀,hs,hp,F,Y,U,W,h₁,q,hq,hq',a,g,h₂⟩ := he
  obtain ⟨E₁,h₃,hm,hn⟩ := nice hz hst hp
  have h₄ : ∀ z, E₁ z → P z := fun z he => hs z (h₃ z he)
  have hf₁ : Separate E₁ f :=
    ⟨fun _ => Response.smaller (hf.1 _) (fun _ he => h₄ _ he),
      fun _ => Response.smaller (hf.2 _) (fun _ he => h₄ _ he)⟩
  have h₅ : Plane.represents π m T.fine T.coarse E₁ f F Y U W :=
    fun s t he => h₁ s t (h₃ (s,t) he)
  obtain ⟨M⟩ := assembly (w:=94*w) T cover hc hb hz hm hn hf₁ hl h₅ hq hq'
    (b:=b) (c:=c) (M:=a) (g:=g) (fun s t he => h₂ s t (h₃ (s,t) he))
  exact ⟨⟨M.left,M.right,M.D,M.pos,M.bound,M.s,M.t,M.g,M.E,fun e he => h₄ _ (M.sub e he),
    M.mass,M.close⟩⟩

#print axioms linked
end Cyclic.Orders.Joint.Scale
end
