import OrdersComparisonModel

/-! Fit the shared model on the sampled integer box. -/
noncomputable section
namespace Cyclic.Orders.Joint.Comparison
open Finset
open Cube (pr)
open Rectify (Admissible Long Within)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I C X V G E W : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
  [AddCommGroup X] [AddCommGroup G] [AddCommGroup V]
  [NormedAddCommGroup E] [NormedAddCommGroup W] {π : E →+ V} {β : W →+ G}
  {S : X → Prop} {D : I → Prop} {R L δ τ : ℝ} {M N : ℕ}
  {v : I → G →+ V} {A : I → X →+ V}
open Rectify (inner base Sample)
open Catalogue (outer narrow inside_small)

variable {J : Type} [Fintype J] [NormedSpace ℝ W] {H : J → ℕ}
  {A₀ : I → (J → ℤ) →+ V} {α : ℝ} {N' : ℕ} {L' L₀ : ℝ}

namespace Reading
variable (T : Reading π M R δ C D (Within H) v A₀)

theorem box (h : Detects π β (Gradient.three M) N (Gradient.triple M R) L τ D v T.group)
    (ht : 0 ≤ τ) (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (hl : Long β L₀) (he : Gradient.Enough L₀ N L)
    (hs : ∀ y, Admissible β (Gradient.height N) (Gradient.price J N L) y →
      ∀ i, D i → Admissible π N' L' (v i y))
    (ha : 0 ≤ α)
    (hm : Counting.size C * α + δ ≤ (pr D - 2100*Catalogue.loss₃ C δ τ)*(1/2)) :
    ∃ F : (J → ℤ) →+ G, α^2/2 ≤ pr (fun i => D i ∧ α^2/2 ≤ pr (fun z : Sample (narrow H) =>
      Admissible π (N'*M) (M*L'+N'*R) (A₀ i (base z)-v i (F (base z))))) := by
  have r := Rectify.central H
  refine T.model h ht (base (H:=narrow H)) (base (H:=outer H))
    (fun i => r.subset _ (inside_small H i)) r.base r.pair
    (fun i => r.moved _ (inside_small H i)) ?_ ha hm
  intro i hi
  obtain ⟨F,hF⟩ := Gradient.slope hdiv (inner H) (T.val i) _ _ r.shift
    (fun z => show Within (narrow H) (base z) from fun j => by
      simp only [base,Int.natAbs_natCast]
      exact Nat.le_of_lt_succ (z j).isLt) hl he hi
  refine ⟨F,fun z => Admissible β (Gradient.height N) (Gradient.price J N L)
    (T.val i (base z) - F (base z)),?_,fun z hz => hs _ hz⟩
  rw [Cube.pr_not] at hF
  linarith only [hF]

#print axioms box
end Reading
end Cyclic.Orders.Joint.Comparison
end
