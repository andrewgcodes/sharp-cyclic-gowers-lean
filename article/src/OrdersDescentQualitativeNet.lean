import OrdersDescentQualitativeDefs
import OrdersCoordDecoder

/-! A finite uniform net with admissible centres for one fixed readout
Lipschitz bound. Its construction is independent of the period and orbit. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Metric
open scoped Classical NNReal
set_option autoImplicit false
variable {d s : ℕ} {C ε : ℝ}

theorem bounded_net {X : Type} [MetricSpace X] [CompactSpace X]
    (hC : 1 ≤ C) (he : 0 < ε) :
    ∃ S : Finset C(X,ℂ), (∀ A ∈ S, ∀ x, ‖A x‖ ≤ 1) ∧
      ∀ f : C(X,ℂ), (∀ x, ‖f x‖ ≤ 1) → LipschitzWith ⟨C,zero_le_one.trans hC⟩ f →
        ∃ A ∈ S, ∀ x, ‖f x - A x‖ ≤ ε := by
  have hC' : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨T,_,hT,ht⟩ := (isCompact_univ (X := X)).finite_cover_balls
    (show 0 < ε/3/C by positivity)
  let _ := hT.fintype
  let D := {f : C(X,ℂ) // (∀ x, ‖f x‖ ≤ 1) ∧ LipschitzWith ⟨C,hC'.le⟩ f}
  let eval : D → (T → ℂ) := fun f x => f.val x.val
  have hsub : Set.range eval ⊆ closedBall 0 1 := by
    rintro _ ⟨f,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun x => f.property.1 _)
  have hb := (isCompact_closedBall (0 : T → ℂ) 1).totallyBounded.subset hsub
  obtain ⟨A,hA,ha,hcover⟩ := Metric.finite_approx_of_totallyBounded hb _
    (show 0 < ε/3 by positivity)
  let _ := ha.fintype
  choose g hg using fun x : A => hA x.property
  refine ⟨univ.image (fun x => (g x).val),?_,?_⟩
  · intro f hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    exact (g x).property.1
  intro f hu hl
  let f' : D := ⟨f,hu,hl⟩
  obtain ⟨a,ha',h⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_range_self (f := eval) f'))
  let x : A := ⟨a,ha'⟩
  refine ⟨(g x).val,mem_image_of_mem _ (mem_univ x),fun y => ?_⟩
  obtain ⟨z,hz,hy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  have hdist : dist (eval f') (eval (g x)) < ε/3 := by rw [hg]; exact h
  have hmid : dist (f z) ((g x).val z) ≤ ε/3 :=
    (dist_le_pi_dist (eval f') (eval (g x)) (⟨z,hz⟩ : T)).trans hdist.le
  have h₁ : dist (f y) (f z) ≤ C * dist y z := hl.dist_le_mul _ _
  have h₂ : dist ((g x).val z) ((g x).val y) ≤ C * dist z y :=
    (g x).property.2.dist_le_mul _ _
  have h₃ : C * dist y z < ε/3 := (lt_div_iff₀' hC').mp hy
  rw [dist_comm z y] at h₂
  rw [← dist_eq_norm_sub]
  exact (dist_triangle4 _ (f z) ((g x).val z) _).trans (by linarith)

theorem linear_cover (G : Model d) (hs : G.step = s-1) (hC : 1 ≤ C) (he : 0 < ε) :
    ∃ S : Finset (Entry s), ∀ {p : ℕ} [NeZero p] {a : Vec d}, G.Linear p a →
      ∀ {F : Vec d → ℂ}, G.Decoder 1 C F →
      ∃ B ∈ S, ∃ g : Cycle B.model p, ∀ x : ZMod p, ‖F (G.orbit a x) - B.term g x‖ ≤ ε := by
  obtain ⟨T,ht,hT⟩ := bounded_net (X := G.Space) hC he
  let A : T → Entry s := fun t => ⟨d,G,hs,t.val,ht t.val t.property⟩
  refine ⟨T.attach.image A,?_⟩
  intro p _ a ha F hF
  obtain ⟨u,hu,hb,hl⟩ := hF.quotient (zero_le_one.trans hC)
  obtain ⟨v,hv,hclose⟩ := hT ⟨u,hl.continuous⟩ hb hl
  obtain ⟨g,hg⟩ := cycle_of_linear ha
  refine ⟨A ⟨v,hv⟩,mem_image_of_mem _ (mem_attach ..),g,fun x => ?_⟩
  change ‖F (G.orbit a x) - v (G.project (g.rep x))‖ ≤ ε
  rw [G.project_eq.mpr (hg x),← hu]
  exact hclose _

#print axioms bounded_net
#print axioms linear_cover
end Cyclic.Orders.Nil.Balance
end
