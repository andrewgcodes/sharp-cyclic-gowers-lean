import SharpRegularNet
import SharpControlSparse

/-!
# Transfer of the sharp dimension bound

The Haar test is selected on each model before regularity is used.
In particular neither the error tolerance nor the power of the
correlation depends on a complexity value returned by regularity.
-/
noncomputable section
namespace Cyclic.Sharp.Regular
open Coord Transfer Finset
open scoped BigOperators Classical ComplexConjugate NNReal
set_option autoImplicit false
variable {p d : ℕ} [NeZero p] {s : Stage} {δ η : ℝ}

def Net.list (N : Net s d δ η) : Finset Source :=
  N.req.points.image fun t => observe s.G t.2

lemma Net.cover {x : Source} (N : Net s d δ η) (hx : x ∈ N.list) : x.Cover d := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  exact N.covers t ht

theorem Net.extract (N : Net s d δ η) (hδ : 0 < δ) (hη : 0 < η)
    {f e r : ZMod p → ℂ} {F : Readout s.G} {u : ZMod p → Vec s.d}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ Gowers.U 4 f)
    (hF : F ∈ s.family) (hp : s.G.Polynomial u) (hb : Balanced N.req u)
    (hd : ∀ x, f x = pull s.G u F x + e x + r x)
    (he : (𝔼 x, ‖e x‖) ≤ Error δ η) (hr : ∀ x, ‖r x‖ ≤ 2)
    (hr' : Gowers.U 4 r ≤ N.req.tol) :
    ∃ x ∈ N.list, ∃ v : ZMod p → Vec x.d, x.G.Polynomial v ∧
      η/4 ≤ ‖𝔼 a, f a * conj (x.F (v a))‖ := by
  have hl := structured_large hδ hf (fun x => s.unit F hF (s.G.project (u x))) hr
    (he.trans (min_le_left _ _)) (hr'.trans (N.small.trans (min_le_left _ _))) hd hu
  obtain ⟨g,hg,hfg⟩ := N.approx F hF
  have ha (x) : ‖pull s.G u F x - pull s.G u g x‖ ≤ Budget δ η := by
    rw [← dist_eq_norm_sub]
    exact (ContinuousMap.dist_apply_le_dist _).trans hfg
  have ht : 0 < Budget δ η := by unfold Budget;positivity
  have hgap := U4_gap ht ha
  have hs : δ/4 ≤ Gowers.U 4 (pull s.G u g) := by
    have h₀ : Budget δ η ≤ δ/8 := min_le_left _ _
    change δ/2 ≤ Gowers.U 4 (pull s.G u F) at hl
    linarith only [hl,h₀,hgap,hδ]
  obtain ⟨Ψ,hΨ⟩ := N.eligible g hg (balance_high hb hg hδ N.transfer hs)
  have hw := N.uniform (g,Ψ) hΨ p u hp r hr hr'
  have hscore : 7*η/8 ≤ ‖pairing (pull s.G u g) (pull s.G u Ψ)‖ := by
    have h₁ := (hb.point (g,Ψ) hΨ).trans (N.small.trans (min_le_right _ _))
    have h₂ := N.score (g,Ψ) hΨ
    have h₃ := norm_sub_norm_le (pointPair s.G g Ψ) (pairing (pull s.G u g) (pull s.G u Ψ))
    dsimp only at h₁ h₂
    linarith only [h₁,h₂,h₃]
  refine ⟨observe s.G Ψ,mem_image_of_mem _ hΨ,u,hp,?_⟩
  exact pairing_lower (fun x => N.unit (g,Ψ) hΨ _) (fun x => (ha x).trans (min_le_right _ _))
    (he.trans (min_le_right _ _)) hw hd hscore

theorem prime_transfer (reg : Regularity) (ht : HaarTests) : FinitePrime := by
  obtain ⟨C,h⟩ := ht
  refine ⟨9*C+1,?_⟩
  intro n hn
  let δ := eps n
  let η := eps (C*(n+3))
  let d := C*(n+3)^2
  have hδ : 0 < δ := by unfold δ eps;positivity
  have hη : 0 < η := by unfold η eps;positivity
  have avail (s : Stage) : Available s d δ η := by
    intro F hF hf
    have he : eps (n+3) = δ/8 := by
      unfold δ eps
      rw [pow_add,div_div]
      norm_num
    exact h (n+3) (by omega) s.G F (s.unit F hF) (by rwa [he])
  let N := fun s : Stage => Classical.choice (make_net hδ hη (avail s))
  obtain ⟨T,P,hP⟩ := reg (Error δ η) (by unfold Error;positivity) (fun s => (N s).req)
  refine ⟨T.biUnion (fun s => (N s).list),P,?_,?_⟩
  · intro x hx
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hx
    apply ((N s).cover hs).mono
    unfold d
    calc
      _ ≤ C * (3*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := by nlinarith [show 0 ≤ n^2 by omega]
  intro p _ hp ht f hf hu
  obtain ⟨s,hs,F,hF,u,hp',hb,e,r,hd,he,hr,hr'⟩ := hP p hp ht f hf
  obtain ⟨x,hx,v,hv,hc⟩ := (N s).extract hδ hη hf hu hF hp' hb hd he hr hr'
  refine ⟨x,mem_biUnion.mpr ⟨s,hs,hx⟩,v,hv,le_trans ?_ hc⟩
  have he : η/4 = eps (C*(n+3)+2) := by unfold η eps;rw [pow_add,div_div];norm_num
  rw [he]
  apply eps_mono
  nlinarith

theorem cyclic_of_regularity (reg : Regularity) (ht : HaarTests) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ f : ZMod N → ℂ,
        (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U 4 f →
        ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (2/δ))^2 ∧
          ∃ G : Coord.Model d, G.Realized ∧ ∃ g : G.Point, g^N ∈ G.lattice ∧
            ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧ (∀ x, ‖F x‖ ≤ 1) ∧
              LipschitzWith L F ∧ G.WordLipschitz L F ∧
              (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (g ^ x.val)))‖ :=
  upper_of_finite (prime_transfer reg ht)

#print axioms prime_transfer
#print axioms cyclic_of_regularity
end Cyclic.Sharp.Regular
