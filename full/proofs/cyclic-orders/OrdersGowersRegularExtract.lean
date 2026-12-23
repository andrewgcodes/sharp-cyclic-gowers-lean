import OrdersGowersRegularNet

/-! Transfer a single regular decomposition to a fixed member of its
finite quotient list. The error at the net point is absorbed into the
exceptional term before the cube and correlation estimates. -/
noncomputable section
namespace Cyclic.Orders.Nil.Regular
open Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s p d D n : ℕ} {δ η ε : ℝ}

open Transfer

variable {A : Stage s}
namespace Plan
variable (N : Plan A D δ η)

def list := N.menu.image Choice.target

lemma good {t : Source} (ht : t ∈ N.list) : t.Good s D := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  exact b.good

variable [NeZero p] {u : ZMod p → Vec A.d}
variable {f e r : ZMod p → ℂ}

lemma corner_bound (hη : 0 < η) (hp : A.G.Polynomial u) {b : Choice A D η}
    (hb : b ∈ N.menu) (hr : Gowers.U s r ≤ N.req.tol) (hm : (𝔼 x, ‖r x‖) ≤ 3) :
    ‖correlation r (pull A.G u b.ψ)‖ ≤ η/8 := by
  refine (b.corner u hp r).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ η/48)
  have h₂ := (mul_le_mul_of_nonneg_left hr b.nonneg).trans (N.cheap _ hb)
  linarith only [h₁,h₂]

lemma score (h : Balanced N.req u) {b : Choice A D η} (hb : b ∈ N.menu) :
    η/2 - η/16 ≤ ‖correlation (pull A.G u b.g) (pull A.G u b.ψ)‖ := by
  have he : ‖A.G.pairing b.g b.ψ - correlation (pull A.G u b.g) (pull A.G u b.ψ)‖ ≤ η/16 :=
    (h.point _ (N.tested b hb)).trans N.points
  have hu := norm_sub_norm_le (A.G.pairing b.g b.ψ)
    (correlation (pull A.G u b.g) (pull A.G u b.ψ))
  linarith only [he,hu,b.score]

theorem extract (hδ : 0 < δ) (hη : 0 < η) {F : A.G.Readout}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : δ ≤ Gowers.U s f)
    (hF : F ∈ A.family) (hp : A.G.Polynomial u) (hb : Balanced N.req u)
    (hd : ∀ x, f x = pull A.G u F x + e x + r x)
    (he : (𝔼 x, ‖e x‖) ≤ error s δ η) (hr : Gowers.U s r ≤ N.req.tol) :
    ∃ t ∈ N.list, ∃ v : ZMod p → Vec t.d, t.G.Polynomial v ∧
      η/8 ≤ ‖𝔼 x, f x * conj (t.F (v x))‖ := by
  obtain ⟨g,hg,hgA,ha⟩ := N.approx F hF
  let E (x : ZMod p) := pull A.G u F x - pull A.G u g x + e x
  have hd' (x : ZMod p) : f x = pull A.G u g x + E x + r x := by
    rw [hd]; unfold E; ring
  have hx (x : ZMod p) : ‖pull A.G u F x - pull A.G u g x‖ ≤ error s δ η := by
    rw [← dist_eq_norm_sub]
    exact (ContinuousMap.dist_apply_le_dist _).trans ha
  have hE : (𝔼 x, ‖E x‖) ≤ 2 * error s δ η := net_error hx he
  have hhalf : error s δ η ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hm : (𝔼 x, ‖r x‖) ≤ 3 :=
    residual_mean hf (fun x => A.unit g hgA (A.G.project (u x))) hd'
      (by linarith only [hE,hhalf])
  have hcube : (𝔼 x, ‖E x‖) ≤ δ^(2^s)/4 := by
    have h : error s δ η ≤ δ^(2^s)/8 := min_le_left _ _
    linarith only [h,hE]
  have hc : (𝔼 x, ‖E x‖) ≤ η/8 := by
    have h : error s δ η ≤ η/16 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h,hE]
  have hlarge := structured_large s hδ hf hd' hu hcube (hr.trans N.uniform)
  obtain ⟨b,hb',rfl⟩ := N.select g hg (high hδ N.cubes hb hg hlarge)
  have hw := N.corner_bound hη hp hb' hr hm
  have ht := correlation_lower (fun x => b.unit (A.G.project (u x))) hd' hc hw (N.score hb hb')
  obtain ⟨v,hv,hv'⟩ := b.realizes u hp
  refine ⟨b.target,mem_image_of_mem _ hb',v,hv,?_⟩
  simp only [hv']
  exact ht

end Plan
#print axioms Plan.extract

end Cyclic.Orders.Nil.Regular
end
