import OrdersArrayLiftUniform

/-! Simultaneous observation in arbitrary degree, before
periodization. The realized model retains each cumulative
layer bound as well as both unit heights. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {K : ℝ} {X : ℤ × Sample m → Vec d}


theorem array_curve (hl : IntegerLaw G) (hs : SignedAxes G) (hx : JointFamily G.w X)
    (h : profile G.w G.step A n) (hk : 1 ≤ G.step) (hn : 1 ≤ n) (hm : m ≤ A*n) :
    ∃ e ≤ layerCost G.step A*n^(G.step-1), ∃ H : Model e, H.step = G.step ∧
      H.Realized ∧ H.Rationality 1 ∧ H.PresentationHeight 1 ∧
      profile H.w G.step (layerCost G.step A) n ∧
      ∃ g : ℤ → Vec e, H.Curve g ∧ Uniform G H X g n (chainRate G.step A) := by
  have hc : Closed G m := closed_of_integer G hl m
  obtain ⟨hr,hp⟩ := model_heights G m hc hs
  obtain ⟨g,hg,he⟩ := curve_control hc hs hx
  refine ⟨dim G m,dim_bound G m h hn hm hk,(raw G m hc).model,rfl,model_realized G m hl hs,
    hr,hp,model_profile h hn hm,g,hg,?_⟩
  exact uniform_of_controls h hk hn hm (he _ (one_le_pow₀ (by norm_num)))

#print axioms array_curve

end Cyclic.Orders.Joint.ArrayLift
end
