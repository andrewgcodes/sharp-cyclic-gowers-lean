import OrdersScaleResidual

/-! Simultaneous affine and coarse conclusions on a common
restriction of one oriented pair domain. -/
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
variable {b : ℕ}

set_option maxHeartbeats 2000000 in
theorem tail (hz : Lifts n Z)
    (hC : enlarge v n ^ 7 ≤ C) (hC' : enlarge (b+(v+1)) n ^ 7 ≤ C)
    (hp : eps v ≤ pr P)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (h : Row π m P f A.fine A.coarse F U) (hf : Internal π m P f)
    (h₀ : Coarse π m (fun z => P (z.2,z.1)) A.coarse (Function.swap f))
    (hl : Long π L) (hL : 2^(48*(v+1)+m+7) ≤ L)
    (hL' : 2^(4*(2*(b+(v+1))+1)+m+6) ≤ L)
    (hA : AffineAt (v+1) b p) (hd : r*d ≤ 2^(48*(v+1)))
    (cover : V →+ G) (hc : Function.Surjective cover) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(b+36*(v+1)) ∧
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2^(3*(2*(b+(v+1))+1)) ∧
    ∃ M : Term p r b V, ∃ g : Coeff r → Coeff r → G, ∃ T : ZMod p × ZMod p → Prop,
      (∀ z, T z → P z) ∧ eps (4*(4*(2*(b+(v+1))+1))) ≤ pr T ∧
      ∀ x y, T (x,y) →
        Close π (2^overhead v n m b)
          (q • F x (A.fine y) - cover (M.form A.fine x y)) ∧
        Close π (2^(residualCost (b+(v+1)) n m+1))
          (s • remove f F A.fine x y - g (A.coarse x) (A.coarse y)) := by
  obtain ⟨q,hq,hq',M,E₁,h₁,h₂,he⟩ := approximate A hz hC hp hs h hf hl hL hA hd cover hc
  have hs' := fun s t (ht : E₁ (s,t)) s' t' (ht' : E₁ (s',t')) =>
    hs s t (h₁ _ ht) s' t' (h₁ _ ht')
  obtain ⟨s,hp,hb,g,T,hT,hμ,hh⟩ := remainder A hz hC' h₂ hs' (h.weaken le_rfl h₁)
    (Coarse.weaken h₀ le_rfl (fun z hz => h₁ _ hz)) hl hL'
  exact ⟨q,hq,hq',s,hp,hb,M,g,T,fun z ht => h₁ _ (hT z ht),hμ,fun _ _ ht =>
    ⟨he _ _ (hT _ ht),hh _ _ ht⟩⟩

#print axioms tail
end Cyclic.Orders.Joint.Scale
end
