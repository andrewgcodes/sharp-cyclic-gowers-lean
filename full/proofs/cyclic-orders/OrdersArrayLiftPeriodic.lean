import OrdersArrayLiftTransportLaw

/-! For sample-dependent left translations, carry the
whole live group into one model. Every existing orbit keeps
its period, while the readout at each integer site recovers
the translated coset with a common pair of metric bounds. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}
variable {x : Vec d}
variable {I : Sample m → Vec d} {z : Sample m} {K : ℝ}


def Observes {e : ℕ} (G : Model d) (H : Model e) (X : Sample m → Vec d)
    (φ : Vec d → Vec e) (F : Sample m → Vec e → Vec d) (n L : ℕ) :=
  ∀ z, Nil.integral z → (∀ i, |z i| ≤ (2:ℝ)^n) →
    (∀ x, G.EquivMod (G.mul (X z) x) (F z (φ x))) ∧
    ∀ v u, G.wordDist (F z v) (F z u) ≤ (2:ℝ)^(L*n) * H.wordDist v u ∧
      G.dist (F z v) (F z u) ≤ (2:ℝ)^(L*n) * H.dist v u

theorem periodic_array (hl : IntegerLaw G) (hs : SignedAxes G)
    (hx : Filtered G.w 0 X) (hp : profile G.w G.step A n)
    (hk : 1 ≤ G.step) (hn : 1 ≤ n) (hm : m ≤ A*n) :
    ∃ e ≤ layerCost G.step A*n^(G.step-1), ∃ H : Model e, H.step = G.step ∧
      H.Realized ∧ H.Rationality 1 ∧ H.PresentationHeight 1 ∧
      IntegerLaw H ∧ SignedAxes H ∧ profile H.w G.step (layerCost G.step A) n ∧
      ∃ φ F, Transport G H φ ∧ Observes G H X φ F n (chainRate G.step A) := by
  have h : Closed G m := closed_of_integer G hl m
  obtain ⟨hr,hH⟩ := model_heights G m h hs
  obtain ⟨I,hi,hz,hb⟩ := integer_gauge hl hx
  let B := correction G X I
  refine ⟨dim G m,dim_bound G m hp hn hm hk,(raw G m h).model,rfl,
    model_realized G m hl hs,hr,hH,lifted_integer G m h hl,lifted_signed G m h hs,
    model_profile hp hn hm,conjugateMap h hi,
    fun z => readSite G m h (B z) z,conjugate_transport h hl hi hz,?_⟩
  intro z ht hbox
  exact ⟨recover_left h hi hz X ht,site_priced h hs (B:=B) hb hp hk hn hm ht hbox⟩

#print axioms periodic_array

end Cyclic.Orders.Joint.ArrayLift
end
