import OrdersScaleAffine
import OrdersOrderedQuad

/-! Select many internal quadruples with a common dense
set of completions, inside any popular pair domain. -/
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
variable {H : Type} [Fintype H] [AddCommGroup H]

def points (P : H × H → Prop) (q : H × H × H) (t : H) :=
  Quad (fun s => P (s,t)) q

theorem many {P : H × H → Prop} (hm : 1 ≤ m) (hp : eps m ≤ pr P) :
    eps (12*m) ≤ pr (fun q => eps (12*m) ≤ pr (points P q)) := by
  have h := Ordered.many_quads (fun _ _ => (⟨0,by positivity⟩ : Ordered.Idx m))
    (fun s t => P (s,t)) hm hp
  exact h.trans (Cube.pr_mono fun _ h' => h'.2)

lemma selected {P : H × H → Prop} {S : H → Prop} (h : ∀ s t, P (s,t) → S s)
    {q : H × H × H} (he : eps m ≤ pr (points P q)) : Quad S q := by
  obtain ⟨t,hq⟩ := Cube.pr_exists ((eps_pos m).trans_le he)
  exact ⟨h _ _ hq.1,h _ _ hq.2.1,h _ _ hq.2.2.1,h _ _ hq.2.2.2⟩

#print axioms many
end Cyclic.Orders.Joint.Scale
end
