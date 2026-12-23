import OrdersBothCoordinate

/-! The common scaled estimate controls the evaluated
term on every actual choice of its fine argument. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts Freiman Realizes StableGrid)
open NearFour.Slope (alt4 Quad)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Refine
open TripleSlope (turn entry)
variable {p d n v : ℕ} [NeZero p] {X : ZMod p → Vec d} {D : Point (ZMod p) → Prop}


open Return.Anchored.Plan.Packet (point Panel)
open TripleSlope (companion entry)
open NearFour.Metric (Close)
open Joint.Scale (projected bundle)
open NearFour.ShortGrid (Coeff)
variable {i j l : Fin 3} {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {g : ZMod p → ZMod p → G} {m : ℕ}

variable {a K C : ℕ} {Z : ZMod p → Vec d} (A : Joint.Chart.Data n K C Z)
  {B : ZMod p × ZMod p → Coeff d →+ G}
  {d₀ : ℕ} {π₀ : Vec d₀ →+ G}

theorem evaluate (hK : 2 ≤ K) (hC : K^7 ≤ C)
    (h : Chosen (bundle π₀ A.weight) m D i (column A B))
    (x : ZMod p)
    (ha : (d:ℝ)*((((K^2)^10:ℕ):ℝ)*2^m) ≤ 2^a) :
    (∀ z q, Quad (fun y => D (point i y z x)) q →
      Close π₀ (2^a) (alt4 (fun y => ordinary A i B (point i y z x)) q)) ∧
    (∀ z q, Quad (fun y => D (point i z y x)) q →
      Close π₀ (2^a) (alt4 (fun y => ordinary A i B (point i z y x)) q)) := by
  constructor
  · intro z q hq
    have he := h.1 z q (Alternating.weaken hq (fun _ h => ⟨x,h⟩))
    have hu := Joint.Scale.contract_quad A hK hC (F:=fun t => B (t,z)) (q:=1)
      (u:=q) (v:=m) (π₀:=π₀) (by simpa only [one_smul,column] using he) x ha
    simpa only [one_smul,alt4,at_point,AddMonoidHom.sub_apply,AddMonoidHom.add_apply] using hu
  intro z q hq
  have he := h.2 z q (Alternating.weaken hq (fun _ h => ⟨x,h⟩))
  change Close _ _ (alt4 (fun t => A.pack (B (z,t))) q) at he
  have hu := Joint.Scale.contract_quad A hK hC (F:=fun t => B (z,t)) (q:=1)
    (u:=q) (v:=m) (π₀:=π₀) (by simpa only [one_smul] using he) x ha
  simpa only [one_smul,alt4,at_point,AddMonoidHom.sub_apply,AddMonoidHom.add_apply] using hu

theorem internal (hK : 2 ≤ K) (hC : K^7 ≤ C)
    (h : Chosen (bundle π₀ A.weight) m D i (column A B))
    (hz : Good Z n D i) (ha : (d:ℝ)*((((K^2)^10:ℕ):ℝ)*2^m) ≤ 2^a) :
    Inside π₀ a D (ordinary A i B) := by
  refine all_paths _ i ?_ (fun z x => (evaluate A hK hC h x ha).1 z)
    (fun z x => (evaluate A hK hC h x ha).2 z)
  intro x y q hq
  rw [own A hz _ _ _ hq]
  exact ⟨0,by rw [norm_zero];positivity,map_zero _⟩

#print axioms internal
end Refine
end Cyclic.Orders.Joint.Response
end
