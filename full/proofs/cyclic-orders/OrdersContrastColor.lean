import OrdersContrastMeasured

/-! Apply the Freiman color cut on the retained incidences.
After it, all internal quadruples in the projection have a
bounded discrepancy in the given metric. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts Freiman)
open NearFour.Slope (alt4 Quad)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Rectify (Long)
open Chart (Data marked)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m v b K C : ℕ} [NeZero p]
    {V E G : Type} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {P : ZMod p × ZMod p → Prop}
    {Z : ZMod p → Vec r}


omit [NeZero p] in
theorem close_quad {S : ZMod p → Prop} {q : ZMod p × ZMod p × ZMod p}
    {f : ZMod p → G} (h : Quad S q) (hz : Freiman S Z)
    (A : V →+ G) (c : V) (W : Vec r →ₗ[ℝ] V)
    (hf : ∀ x, S x → Close π R (f x - A (c + W (Z x)))) :
    Close π (R+R+(R+R)) (alt4 f q) := by
  have H := Rectify.sub ((hf _ h.1).add (hf _ h.2.1))
    ((hf _ h.2.2.1).add (hf _ h.2.2.2))
  have he := hz _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2 (by abel)
  have hh := congrArg (fun v => A (W v)) he
  simp only [map_add] at hh H
  have ht : A (W (Z q.1)) = A (W (Z q.2.2)) + A (W (Z (q.1+q.2.1-q.2.2))) -
      A (W (Z q.2.1)) := eq_sub_of_add_eq hh
  rw [ht] at H
  unfold alt4
  convert H using 1
  abel

theorem color_on {S : ZMod p → Prop} {f : ZMod p → G}
    (hp : eps v ≤ pr (fun z => P z ∧ S z.1)) (hz : Lifts b Z)
    (A : V →+ G) (c : V) (W : Vec r →ₗ[ℝ] V)
    (hf : ∀ x, S x → Close π (2^n) (f x - A (c + W (Z x)))) :
    ∃ T : ZMod p → Prop, eps (v+(2*b+4)) ≤ pr (fun z => P z ∧ T z.1) ∧
      ∀ q, Quad T q → Close π (2^(n+2)) (alt4 f q) := by
  obtain ⟨u,hu⟩ := NearFour.Exact.freiman_color hz
  obtain ⟨i,hi⟩ := Ordered.freeze_tag (j:=2*b+4) (fun z => u z.1) hp
  let T := fun x => u x = i ∧ S x
  have he : Freiman T Z := fun x y z w h₁ h₂ h₃ h₄ =>
    hu i x y z w h₁.1 h₂.1 h₃.1 h₄.1
  refine ⟨T,hi.trans (Cube.pr_mono (fun _ h => ⟨h.2.1,h.1,h.2.2⟩)),fun q hq => ?_⟩
  apply (close_quad hq he A c W (fun x hx => hf x hx.2)).mono
  rw [pow_add]
  exact le_of_eq (by ring)

#print axioms color_on
end Cyclic.Orders.Joint.Scale
end
