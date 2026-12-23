import OrdersArrayLiftBox

/-! The same site bound applies on every integer box.
The curve and its correcting translation are chosen
before the radius or any subset of sites is specified. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {K : ℝ} {X : ℤ × Sample m → Vec d}


def siteCost (d m k : ℕ) (K : ℝ) :=
  (1 + d * boxCost m k K)^k * K^k

lemma siteCost_nonneg (d m k : ℕ) (hK : 1 ≤ K) : 0 ≤ siteCost d m k K := by
  have := boxCost_nonneg m k hK
  unfold siteCost
  positivity

lemma word_congr {x x' y y' : Vec d} (hx : G.EquivMod x x') (hy : G.EquivMod y y') :
    G.wordDist x y = G.wordDist x' y' :=
  congrArg sInf (Model.costs_congr (S:=Model.isAxis) hx hy)

theorem read_box (h : Closed G m) (hs : SignedAxes G) {B : Sample m → Vec d}
    (hb : ∀ a, Small (G.w a) (fun z => B z a))
    (hK : 1 ≤ K) {z : Sample m} (hz : Nil.integral z) (hp : ∀ a, |z a| ≤ K)
    (v u : Vec (dim G m)) :
    G.wordDist (readSite G m h (B z) z v) (readSite G m h (B z) z u) ≤
      siteCost d m G.step K * (raw G m h).model.wordDist v u ∧
    G.dist (readSite G m h (B z) z v) (readSite G m h (B z) z u) ≤
      siteCost d m G.step K * (dim G m * (raw G m h).model.dist v u) := by
  have hh (a : Fin d) : |B z a| ≤ boxCost m G.step K := (hb a).bound (G.degree a) hK hp
  have hr := boxCost_nonneg m G.step hK
  exact ⟨site_word h hs hh hr hz hK hp v u,site_dist h hs hh hr hz hK hp v u⟩

#print axioms siteCost_nonneg
#print axioms word_congr
#print axioms read_box

end Cyclic.Orders.Joint.ArrayLift
end
