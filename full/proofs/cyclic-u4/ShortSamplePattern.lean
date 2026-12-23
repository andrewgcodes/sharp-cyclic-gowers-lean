import ShortSampleMetric
import CoordFibreDefs

/-! Each empirical pattern is one affine cube on k*m bits, including
the zero sample. The whole pattern has a single polynomial orbit. -/

noncomputable section
namespace Cyclic.Coord.Sampling
open Gowers.Glue Finset
set_option autoImplicit false
variable {p k m B : ℕ} [NeZero p]

def bits (ω : Rows k m) : Vertex (k*m) :=
  univ.filter fun r => (finProdFinEquiv.symm r).2 ∈ ω (finProdFinEquiv.symm r).1

def block (Y : Seeds p k m) (a : Fin k × Fin m) : X p k :=
  Pi.single a.1 (Y a.1 a.2)

def dir (Y : Seeds p k m) (i : Fin k) (b : Bool) (r : Fin (k*m)) : X p k :=
  fun j => if j < i ∨ (j = i ∧ b = true) then block Y (finProdFinEquiv.symm r) j else 0

def mask (p : ℕ) [NeZero p] (i : Fin k) (b : Bool) : X p k →+ X p k :=
  AddMonoidHom.mk' (fun x j => if j < i ∨ (j = i ∧ b = true) then 0 else x j) (by
    intro x y
    funext j
    dsimp only [Pi.add_apply]
    split <;> simp)

omit [NeZero p] in
theorem sample_sum (Y : Seeds p k m) (ω : Rows k m) (j : Fin k) :
    ∑ r ∈ bits ω, block Y (finProdFinEquiv.symm r) j = CyclicSampling.sample (ω j) (Y j) := by
  rw [bits, sum_filter, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply,block,Pi.single_apply]
  rw [sum_eq_single j]
  · simp [CyclicSampling.sample]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem pattern_affine (Y : Seeds p k m) (i : Fin k) (b : Bool) (x : X p k) (ω : Rows k m) :
    pattern Y i b ω x = affine (0 + mask p i b x) (dir Y i b) (bits ω) := by
  funext j
  rw [affine,zero_add,Pi.add_apply,Finset.sum_apply]
  by_cases hj : j < i ∨ (j = i ∧ b = true)
  · simp [pattern,dir,mask,hj]
    exact (sample_sum Y ω j).symm
  · simp [pattern,dir,mask,hj]

def cubeCost (k m B : ℕ) := B * (4*(k*m+1)^3)

theorem pattern_orbit {ρ : DistFn p k} (hρ : Fibre.Distance B ρ)
    (Y : Seeds p k m) (i : Fin k) (b : Bool) :
    ∃ d ≤ cubeCost k m B, ∃ G : Model d, G.PresentationHeight (2^B) ∧
      ∃ g : X p k → Vec d, G.Polynomial g ∧
      ∀ x y ω, ρ (pattern Y i b ω x) (pattern Y i b ω y) ≤
        ((2:ℝ)^B * cubeCost k m B) * G.dist (g x) (g y) := by
  obtain ⟨d,hd,G,hG,g,hg,R,hR,hR',he⟩ := hρ
  obtain ⟨P,hP,h⟩ := orbit_dist G hg 0 (mask p i b) (dir Y i b)
  have hc : dim G (k*m) ≤ cubeCost k m B :=
    (dim_le G _).trans (Nat.mul_le_mul_right _ hd)
  refine ⟨_,hc,cubeModel G _,cube_height G _ hG,P,hP,?_⟩
  intro x y ω
  rw [he,pattern_affine,pattern_affine]
  refine (mul_le_mul_of_nonneg_left (h x y (bits ω)) (zero_le_one.trans hR)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hR' (Nat.cast_le.mpr hc) (by positivity)
    (by positivity)) (Model.dist_nonneg _ _ _)

#print axioms pattern_affine
#print axioms pattern_orbit
end Cyclic.Coord.Sampling
end
