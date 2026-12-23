import OrdersGowersRegularError
import OrdersCoordPrimeTest

/-! For each compact family choose a finite net. Every net element with
large Haar average receives one fixed quotient test. The corner estimate
is made uniform over this finite list before invoking regularity. -/
noncomputable section
namespace Cyclic.Orders.Nil.Regular
open Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s p d D n : ℕ} {δ η ε : ℝ}

open Transfer

variable {A : Stage s}

structure Choice (A : Stage s) (D : ℕ) (η : ℝ) where
  g : A.G.Readout
  ψ : A.G.Readout
  target : Source
  good : target.Good s D
  unit : ∀ x, ‖ψ x‖ ≤ 1
  score : η/2 ≤ ‖A.G.pairing g ψ‖
  realizes : ∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec A.d), A.G.Polynomial u →
    ∃ v : ZMod p → Vec target.d, target.G.Polynomial v ∧
      ∀ x, target.F (v x) = ψ (A.G.project (u x))
  L : ℝ
  nonneg : 0 ≤ L
  corner : ∀ {p : ℕ} [NeZero p] (u : ZMod p → Vec A.d), A.G.Polynomial u →
    ∀ r : ZMod p → ℂ, ‖correlation r (pull A.G u ψ)‖ ≤
      η/48 * (𝔼 x, ‖r x‖) + L * Gowers.U s r

def Choice.point (b : Choice A D η) := (b.g,b.ψ)

structure Plan (A : Stage s) (D : ℕ) (δ η : ℝ) where
  req : Demand A
  menu : Finset (Choice A D η)
  uniform : req.tol ≤ δ/4
  cubes : req.tol ≤ (δ/4)^(2^s)
  points : req.tol ≤ η/16
  approx : ∀ F ∈ A.family, ∃ g ∈ req.cubes,
    g ∈ A.family ∧ dist F g ≤ error s δ η
  select : ∀ g ∈ req.cubes, (δ/4)^(2^s) ≤ ‖A.G.meanCube s g‖ →
    ∃ b ∈ menu, b.g = g
  tested : ∀ b ∈ menu, b.point ∈ req.points
  cheap : ∀ b ∈ menu, b.L * req.tol ≤ η/16

lemma common_tol (M : Finset (Choice A D η)) (hη : 0 < η) :
    ∃ u : ℝ, 0 < u ∧ ∀ b ∈ M, b.L*u ≤ η/16 := by
  induction M using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert b M _ ih =>
    obtain ⟨u,hu,hh⟩ := ih
    have hb := b.nonneg
    refine ⟨min u (η/16/(b.L+1)),by positivity,?_⟩
    intro c hc
    rcases mem_insert.mp hc with rfl|ht
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hb).trans ?_
      have hv : 0 < c.L+1 := by positivity
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by positivity : 0 ≤ η/16/(c.L+1))).trans_eq (mul_div_cancel₀ _ hv.ne')
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) c.nonneg).trans (hh c ht)

def Available (A : Stage s) (D : ℕ) (δ η : ℝ) : Prop :=
  ∀ g ∈ A.family, (δ/4)^(2^s) ≤ ‖A.G.meanCube s g‖ → A.G.Capture g D η

lemma make_plan (hs : 2 ≤ s) (hδ : 0 < δ) (hη : 0 < η) (h : Available A D δ η) :
    Nonempty (Plan A D δ η) := by
  obtain ⟨T,hT,hfin,hcover⟩ := A.compact.finite_cover_balls (error_pos s hδ hη)
  let U := hfin.toFinset
  let V := U.filter fun g : A.G.Readout => (δ/4)^(2^s) ≤ ‖A.G.meanCube s g‖
  have hv (g : V) : ∃ b : Choice A D η, b.g = g.val := by
    obtain ⟨hg,hm⟩ := mem_filter.mp g.property
    have hf := hT (hfin.mem_toFinset.mp hg)
    obtain ⟨ψ,t,ht,hb,hp,hu,L,hL,hc⟩ :=
      (h g.val hf hm).source_corner (A.unit g.val hf) hη A.step
        (by omega : 1 ≤ s) (by positivity : 0 < η/48)
    exact ⟨⟨g.val,ψ,t,ht,hb,hp,hu,L,hL,hc⟩,rfl⟩
  choose b hb using hv
  let M := univ.image b
  obtain ⟨u,hu,hsmall⟩ := common_tol M hη
  let t := min (δ/4) (min ((δ/4)^(2^s)) (min (η/16) u))
  let Q : Demand A := ⟨t,by unfold t; positivity,M.image Choice.point,U⟩
  refine ⟨⟨Q,M,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),?_,?_,?_,?_⟩⟩
  · intro F hF
    obtain ⟨g,hg,ha⟩ := Set.mem_iUnion₂.mp (hcover hF)
    exact ⟨g,hfin.mem_toFinset.mpr hg,hT hg,(Metric.mem_ball.mp ha).le⟩
  · intro g hg hhigh
    let y : V := ⟨g,mem_filter.mpr ⟨hg,hhigh⟩⟩
    exact ⟨b y,mem_image_of_mem _ (mem_univ y),hb y⟩
  · intro b hb
    exact mem_image_of_mem _ hb
  · intro b hb
    have ht : t ≤ u := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left ht b.nonneg).trans (hsmall b hb)

#print axioms common_tol
#print axioms make_plan

end Cyclic.Orders.Nil.Regular
end
