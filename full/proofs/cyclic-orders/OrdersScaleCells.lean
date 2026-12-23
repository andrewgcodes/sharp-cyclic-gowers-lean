import OrdersScaleCollapse

/-! One genuine reference pair per coarse class after one
conditional Cauchy–Schwarz step in each axis. Both observations
are on the same restricted domain. -/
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

theorem collapse {u : ZMod p → Coeff r} (hp : eps v ≤ pr P)
    (ht : Coarse π m P u f)
    (hs : Coarse π m (fun z => P (z.2,z.1)) u (Function.swap f)) :
    ∃ g : Coeff r → Coeff r → G, ∃ T : ZMod p × ZMod p → Prop, (∀ z, T z → P z) ∧
      eps (4*v) ≤ pr T ∧ ∀ s t, T (s,t) →
        Close π (2^(m+1)) (f s t-g (u s) (u t)) := by
  obtain ⟨a,ha,hh⟩ := Plane.common u hp
  let Q := fun z : ZMod p × ZMod p => Plane.Both P u a z.2 z.1
  have hq : eps (2*v) ≤ pr Q := hh.trans_eq
    (Cube.pr_equiv (Equiv.prodComm _ _) (fun z => Plane.Both P u a z.1 z.2)).symm
  obtain ⟨b,hb,he⟩ := Plane.common u hq
  let T := fun z : ZMod p × ZMod p => Plane.Both Q u b z.2 z.1
  refine ⟨fun x y => f (a x) (b y),T,fun z hz => hz.1.1,?_,?_⟩
  · rw [show 4*v=2*(2*v) by omega]
    exact he.trans_eq (Cube.pr_equiv (Equiv.prodComm _ _)
      (fun z => Plane.Both Q u b z.1 z.2)).symm
  intro s t h
  have h₁ : Close π (2^m) (f s t - f (a (u s)) t) :=
    hs t s (a (u s)) h.1.1 h.1.2 (ha s).symm
  have h₂ := ht (a (u s)) t (b (u t)) h.1.2 h.2.2 (hb t).symm
  have hx := h₁.add h₂
  rw [sub_add_sub_cancel] at hx
  rwa [pow_succ,mul_two]

#print axioms collapse
end Cyclic.Orders.Joint.Scale
end
