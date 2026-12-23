import OrdersMomentsNearFourBalls
import OrdersMomentsNearFourClusters
import OrdersMomentsNearFourPair

/-! One deterministic update. The one-bound and positivity hold without
accuracy. Accuracy is used for the upper bound on the normalizer and for
transferring the close empirical ball to the target correlation. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Selector
open Finset
open scoped Classical BigOperators
set_option autoImplicit false

variable {I S Y : Type} [Fintype I] [Fintype S] [Fintype Y]
  {m : ℕ} {η R P a : ℝ} {y : I → ℝ} {g f : Y → ℝ} {φ : I → Y → ℂ} {z : S → Y}

omit [Fintype I] in
lemma Adequate.close (hz : Adequate η g φ z) (hη : 0 < η)
    {i j : I} (h : distance (φ j ∘ z) (φ i ∘ z) ≤ η/100) :
    distance (φ j) (φ i) ≤ η/50 := by
  have h₁ := (abs_le.mp (hz.2 j i)).1
  have h₂ := pow_le_pow_left₀ (distance_nonneg _ _) h 2
  rw [distance_sq] at h₂
  apply le_of_sq_le_sq _ (by positivity)
  rw [distance_sq]
  nlinarith only [h₁,h₂,sq_nonneg η]

omit [Fintype I] in
lemma Adequate.high [Nonempty S] (hz : Adequate η g φ z) (hg : ∀ x, |g x| ≤ 1)
    (hη : 0 < η) {i : I} (hi : η/2 ≤ score g (φ i)) (j : I)
    (hj : distance (φ j ∘ z) (φ i ∘ z) ≤ η/100) :
    η/3 ≤ score (g ∘ z) (φ j ∘ z) := by
  have h₁ := (abs_le.mp (hz.1 i)).1
  have h₂ := (abs_le.mp (score_lip (g := g ∘ z) (fun s => hg (z s))
    (φ j ∘ z) (φ i ∘ z))).1
  linarith only [h₁,h₂,hη,hi,hj]

theorem witness_mass [Nonempty S] (hm : Fintype.card I ≤ 2^m) (hη : 0 < η)
    (hR : 0 < R) (hg : ∀ x, |g x| ≤ 1) (hz : Adequate η g φ z) (i : I)
    (hi : y i ≤ R) (hs : η/2 ≤ score g (φ i)) :
    ∃ u : Finset I, (∀ j ∈ u, distance (φ j) (φ i) ≤ η/50) ∧
      1/6 ≤ ∑ j ∈ u, weights m η R y (g ∘ z) (fun l => φ l ∘ z) j := by
  let D := fun j l => distance (φ j ∘ z) (φ l ∘ z)
  have ht (x u v) : D u x ≤ D v u + D v x := by
    unfold D
    rw [distance_comm (φ v ∘ z) (φ u ∘ z)]
    exact distance_triangle _ _ _
  obtain ⟨u,hu,hw⟩ := ball_weight hm hη (W := fun j => taper m R (y j))
    (fun _ => taper_nonneg _ _ _) (fun j => taper_le_one _ hR _)
    (fun _ _ => distance_nonneg _ _) ht i (distance_self _)
    (taper_core hi m) (c := fun j => score (g ∘ z) (φ j ∘ z)) (hz.high hg hη hs)
  exact ⟨u,fun j hj => hz.close hη (hu j hj),hw⟩

theorem update_lower [Nonempty S] (hm : Fintype.card I ≤ 2^m)
    (hη : 0 < η) (hR : 0 < R) (ha : 0 ≤ a) (hg : ∀ x, |g x| ≤ 1)
    (hp : Packed η (B m η) P g φ) (hz : Adequate η g φ z)
    (h : ∀ i, 0 ≤ score f (φ i)) (i : I) (hi : y i ≤ R)
    (hs : η/2 ≤ score g (φ i))
    (hc : ∀ j, distance (φ j) (φ i) ≤ 1/2 → a ≤ score f (φ j)) (hη' : η ≤ 1) :
    a / (6*(2 + Real.exp 1 * P)) ≤
      𝔼 x, f x * update m η R y (g ∘ z) (fun j => φ j ∘ z) (fun j => φ j x) := by
  obtain ⟨u,hu,hw⟩ := witness_mass hm hη hR hg hz i hi hs
  exact pairing_lower ha (weights_nonneg _ _ _ _ _ _) (normalizer hm hη hR y hp hz)
    h hw (fun j hj => hc j ((hu j hj).trans (by linarith only [hη'])))

#print axioms witness_mass
#print axioms update_bound
#print axioms update_nonneg
#print axioms update_lower
end Cyclic.Orders.NearFour.Selector
end
