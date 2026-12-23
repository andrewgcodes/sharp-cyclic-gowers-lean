import OrdersArrayLiftCost

/-! The entire array of sampled cosets is controlled by
one curve in both metrics. The estimate uses no bound on
the original polynomial coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {K : ℝ} {X : ℤ × Sample m → Vec d}


def Controls {e : ℕ} (G : Model d) (H : Model e) (X : ℤ × Sample m → Vec d)
    (g : ℤ → Vec e) (K L : ℝ) : Prop :=
  ∀ z : Sample m, Nil.integral z → (∀ a, |z a| ≤ K) → ∀ x y : ℤ,
    G.wordDist (X (x,z)) (X (y,z)) ≤ L * H.wordDist (g x) (g y) ∧
    G.dist (X (x,z)) (X (y,z)) ≤ L * (e * H.dist (g x) (g y))

theorem curve_control (h : Closed G m) (hs : SignedAxes G) (hx : JointFamily G.w X) :
    ∃ g : ℤ → Vec (dim G m), (raw G m h).model.Curve g ∧
      ∀ K : ℝ, 1 ≤ K → Controls G (raw G m h).model X g K (siteCost d m G.step K) := by
  obtain ⟨B,g,hb,hg,he⟩ := recover G h hx
  refine ⟨g,hg,?_⟩
  intro K hK z hz hp x y
  rw [word_congr (he x z hz) (he y z hz),G.dist_congr (he x z hz) (he y z hz)]
  exact read_box h hs (B:=B) hb hK hz hp (g x) (g y)

theorem metric_curve (h : IntegerLaw G) (hs : SignedAxes G) (hx : JointFamily G.w X) :
    ∃ H : Model (dim G m), H.step = G.step ∧ H.Realized ∧
      H.Rationality 1 ∧ H.PresentationHeight 1 ∧
      ∃ g : ℤ → Vec (dim G m), H.Curve g ∧
        ∀ K : ℝ, 1 ≤ K → Controls G H X g K (siteCost d m G.step K) := by
  have hc : Closed G m := closed_of_integer G h m
  obtain ⟨hr,hp⟩ := model_heights G m hc hs
  exact ⟨(raw G m hc).model,rfl,model_realized G m h hs,hr,hp,curve_control hc hs hx⟩

#print axioms curve_control
#print axioms metric_curve

end Cyclic.Orders.Joint.ArrayLift
end
