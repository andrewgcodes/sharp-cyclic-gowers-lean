import OrdersTripletPromoteMetric

/-! The extension in the row metric gives actual
leaf representations for the new rows and for all their
additive prototypes. -/
noncomputable section
namespace Cyclic.Orders.Joint.Triplet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx Row slice D)
open Coefficients (chain tag)
open NearFour (Vec Formal)
open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (IBox)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n e d r j b l k s m : ℕ} [NeZero p] {W : Vec d} {U : Vec r}
open Cyclic.Orders.Joint.Mixed (Leaf)
open Walks (Palette)
open Menu (eval)
open NearFour.Slope (alt4)
open Cyclic.Orders.Joint.Guide (Pay)
variable {φ ψ : ZMod p → ZMod p → ℝ}
open Ordered (Bounds Tab)
open Coefficients (Err err_bounds pointBalls)
open Ordered (Idx extendCost vanishCost)
open Cyclic.Orders.Joint.Mixed (Family)
open NearFour.Slope (Quad)
variable {Q : ZMod p → ZMod p → ZMod p → ℝ} {S : ZMod p → Prop}

section
set_option maxHeartbeats 4000000 in
theorem complete (hn : 1 ≤ n) (h₁ : ∀ x, S x → RowOK W e n (Q x))
    (h₂ : eps n ≤ pr (fun q => Quad S q ∧ E W e n (alt4 Q q))) :
    ∃ g, Nonempty (Family (extendCost*n) e W g) ∧
      eps (extendCost*n) ≤ pr (fun x => S x ∧ g x = Q x) := by
  have ht := error_bounds (p:=p) e W
  have he := ht.episodes S Q (l:=n) (h₂.trans (Cube.pr_mono
    (fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩)))
  obtain ⟨g,hg,⟨P,hP,h⟩,ha,_⟩ := (row_bounds e W).extend ht hn S Q h₁ he
  choose k hk using h
  choose u v X Y hv using fun a b => extract (hk a b)
  exact ⟨g,⟨⟨fun a => (hg a).some,P,fun i => (hP i).some,k,u,v,X,Y,hv⟩⟩,ha⟩

lemma regular_quad {q : Drop.Trio (ZMod p)} (h : ∀ x, S x → RowOK W e n (Q x))
    (hq : Quad S q) (hn : 4*n ≤ l) : RowOK W e l (alt4 Q q) := by
  have b := row_bounds (p:=p) e W
  obtain ⟨ha,hb,hc,hd⟩ := hq
  exact b.mono (b.sub (b.sub (b.add (h _ ha) (h _ hb)) (h _ hc)) (h _ hd)) (by omega)

#print axioms complete
#print axioms regular_quad
end

/-! Choose additive quadruples with a common set
of first indices. On each such quadruple extend one suffix label
after fixing its horizontal label. -/
section
def length₀ (l : ℕ) := vanishCost 1*(12*l)

set_option maxHeartbeats 3800000 in
theorem transfer (hl : 1 ≤ l) (hn : n ≤ l) (he : e ≤ l) (hm : m ≤ l)
    {active : ZMod p → ZMod p → Prop}
    (hs : eps l ≤ pr (fun z : ZMod p × ZMod p => active z.1 z.2))
    (hrow : ∀ x a, active x a → RowOK W e n (Q x))
    (c : ZMod p → ZMod p → Idx l)
    (h : ∀ q, Matched c q → ∃ u : ZMod p → Idx l,
      ∀ a, active q.1 a ∧ active q.2.1 a ∧ active q.2.2 a ∧ active (q.1+q.2.1-q.2.2) a →
      ∀ x y, u x = u y → IBox m W (alt4 Q q x a - alt4 Q q y a)) :
    ∃ g, Nonempty (Family (extendCost*length₀ l) (length₀ l) W g) ∧
      eps (extendCost*length₀ l) ≤ pr (fun x => (∃ a, active x a) ∧ g x = Q x) := by
  let T := fun x => ∃ a, active x a
  have hT (x) (hx : T x) : RowOK W e n (Q x) := by
    obtain ⟨a,ha⟩ := hx
    exact hrow x a ha
  have hp : 40*(12*l) = length₀ l := by rfl
  have hb : 12*l ≤ length₀ l := by omega
  apply complete (S:=T) (by omega)
  · intro x hx
    exact enlarge_row ((row_bounds e W).mono (hT x hx) (hn.trans (by omega))) (by omega)
  refine (eps_le hb).trans ((Ordered.many_quads c active hl hs).trans (Cube.pr_mono ?_))
  intro q hq
  obtain ⟨u,hu⟩ := h q hq.1
  obtain ⟨a,h₁,h₂,h₃,h₄⟩ := Cube.pr_exists ((eps_pos _).trans_le hq.2)
  have hc : Quad T q := ⟨⟨a,h₁⟩,⟨a,h₂⟩,⟨a,h₃⟩,⟨a,h₄⟩⟩
  have hr := regular_quad hT hc (by omega : 4*n ≤ 12*l)
  let hw : l ≤ 12*l := by omega
  refine ⟨hc,promote hr (by omega) (by omega) (by omega : m ≤ length₀ l) hq.2
    (Batch.widen hw ∘ u) ?_⟩
  exact fun y hy x z hx => hu y hy x z (Batch.widen_inj hw hx)

#print axioms transfer
end

end Cyclic.Orders.Joint.Triplet
end
