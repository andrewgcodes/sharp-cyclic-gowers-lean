import SharpRegularDefs
import SharpShortCorner

/-! A finite list of moment tests for each compact family of readouts.
The tolerance can shrink with this family and all corner-test costs. -/
noncomputable section
namespace Cyclic.Sharp.Regular
open Coord Transfer Finset
open scoped BigOperators Classical ComplexConjugate
set_option autoImplicit false
variable {p : ℕ} [NeZero p] {s : Stage} {δ η : ℝ}

def Budget (δ η : ℝ) := min (δ/8) (η/8)

def Error (δ η : ℝ) := min ((δ/8)^16 / 4^15) (η/8)

def Available (s : Stage) (d : ℕ) (δ η : ℝ) :=
  ∀ F ∈ s.family, (δ/8)^16 ≤ ‖fourth s.G F‖ →
    ∃ Ψ : Readout s.G, (∀ x, ‖Ψ x‖ ≤ 1) ∧ (observe s.G Ψ).Cover d ∧
      η ≤ ‖pointPair s.G F Ψ‖

structure Net (s : Stage) (d : ℕ) (δ η : ℝ) where
  req : Demand s
  small : req.tol ≤ Budget δ η
  transfer : req.tol ≤ (δ/8)^16
  approx : ∀ F ∈ s.family, ∃ f ∈ req.cubes, dist F f ≤ Budget δ η
  eligible : ∀ f ∈ req.cubes, (δ/8)^16 ≤ ‖fourth s.G f‖ → ∃ Ψ, (f,Ψ) ∈ req.points
  unit : ∀ t ∈ req.points, ∀ x, ‖t.2 x‖ ≤ 1
  covers : ∀ t ∈ req.points, (observe s.G t.2).Cover d
  score : ∀ t ∈ req.points, η ≤ ‖pointPair s.G t.1 t.2‖
  uniform : ∀ t ∈ req.points, ∀ (p : ℕ) [NeZero p] (u : ZMod p → Vec s.d),
    s.G.Polynomial u → ∀ r : ZMod p → ℂ, (∀ x, ‖r x‖ ≤ 2) → Gowers.U 4 r ≤ req.tol →
      ‖pairing r (pull s.G u t.2)‖ ≤ η/4

lemma uniform_corner (s : Stage) (T : Finset (Readout s.G × Readout s.G))
    (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ y ∈ T, ∀ (p : ℕ) [NeZero p] (u : ZMod p → Vec s.d),
      s.G.Polynomial u → ∀ r : ZMod p → ℂ, (∀ x, ‖r x‖ ≤ 2) → Gowers.U 4 r ≤ t →
        ‖pairing r (pull s.G u y.2)‖ ≤ η/4 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨t,ht,hu⟩ := ih
    obtain ⟨L,hl,hc⟩ := corner_test s.G a.2 (η/16) (by positivity)
    refine ⟨min t (η/8/(L+1)),by positivity,?_⟩
    intro y hy p _ u hpoly r hr hb
    rcases mem_insert.mp hy with rfl | h
    · let r' := fun x => (2:ℂ)⁻¹ * r x
      have hb' (x) : ‖r' x‖ ≤ 1 := by
        simp only [r',norm_mul,norm_inv,Complex.norm_ofNat]
        linarith [hr x]
      have hval : (2:ℝ)⁻¹ * ‖pairing r (pull s.G u y.2)‖ ≤
          η/16 + L*((2:ℝ)⁻¹ * Gowers.U 4 r) := by
        have h' := hc p u hpoly r' hb'
        have hx : pairing r' (pull s.G u y.2) =
            (2:ℂ)⁻¹ * pairing r (pull s.G u y.2) := by
          simp only [pairing,r',mul_assoc,mul_expect]
        change ‖pairing r' (pull s.G u y.2)‖ ≤ η/16 + L*Gowers.U 4 r' at h'
        rw [hx,norm_mul,norm_inv,Complex.norm_ofNat] at h'
        unfold r' at h'
        rw [Gowers.U_const_mul,norm_inv,Complex.norm_ofNat] at h'
        exact h'
      have he := (le_div_iff₀' (by positivity : 0 < L+1)).mp
        (hb.trans (min_le_right _ _))
      linarith [Gowers.U_nonneg 4 r]
    · exact hu y h p u hpoly r hr (hb.trans (min_le_left _ _))

theorem make_net {d : ℕ} (hδ : 0 < δ) (hη : 0 < η) (h : Available s d δ η) :
    Nonempty (Net s d δ η) := by
  have ht : 0 < Budget δ η := by unfold Budget; positivity
  obtain ⟨T,hts,hT,ha⟩ := s.compact.finite_cover_balls ht
  let U := hT.toFinset
  let V := U.filter fun F => (δ/8)^16 ≤ ‖fourth s.G F‖
  have ex (F) (hf : F ∈ V) : ∃ Ψ : Readout s.G, (∀ x, ‖Ψ x‖ ≤ 1) ∧
      (observe s.G Ψ).Cover d ∧ η ≤ ‖pointPair s.G F Ψ‖ := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hf
    exact h F (hts (hT.mem_toFinset.mp h1)) h2
  choose! g hg hd hm using ex
  let P := V.image fun F => (F,g F)
  obtain ⟨t,ht',hu⟩ := uniform_corner s P hη
  let req : Demand s := ⟨min (Budget δ η) (min ((δ/8)^16) t),by positivity,P,U⟩
  refine ⟨⟨req,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_,?_,?_,?_,?_,?_⟩⟩
  · intro F hF
    obtain ⟨f,hf,hc⟩ := Set.mem_iUnion₂.mp (ha hF)
    exact ⟨f,hT.mem_toFinset.mpr hf,(Metric.mem_ball.mp hc).le⟩
  · intro F hF h1
    exact ⟨g F,mem_image_of_mem _ (mem_filter.mpr ⟨hF,h1⟩)⟩
  · intro y hy
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hy
    exact hg F hF
  · intro y hy
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hy
    exact hd F hF
  · intro y hy
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hy
    exact hm F hF
  · intro y hy p _ u ha r hr hb
    exact hu y hy p u ha r hr (hb.trans ((min_le_right _ _).trans (min_le_right _ _)))

#print axioms make_net
end Cyclic.Sharp.Regular
