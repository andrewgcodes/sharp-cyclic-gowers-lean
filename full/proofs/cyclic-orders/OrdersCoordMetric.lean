import OrdersCoordChain
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Local control and separation for the chain distance
The quantitative argument takes a bound for single steps in the unit box.
Smoothness supplies such a bound for every model. An explicit bound in a
particular model may instead be used throughout.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Model
set_option autoImplicit false
open scoped ContDiff
variable {d : ℕ} {G : Model d} {C : ℝ}

/-- A local bound in the coordinates, with either orientation of each step. -/
structure StepBound (G : Model d) (C : ℝ) : Prop where
  one : 1 ≤ C
  forward : ∀ b x, ‖b‖ ≤ 1 → ‖x‖ ≤ 1 → ‖G.mul b x - x‖ ≤ C * ‖b‖
  backward : ∀ b x, ‖b‖ ≤ 1 → ‖x‖ ≤ 1 → ‖G.mul (G.inv b) x - x‖ ≤ C * ‖b‖

lemma StepBound.pos (h : G.StepBound C) : 0 < C := zero_lt_one.trans_le h.one

private lemma local_lip {f : Vec d × Vec d → Vec d} (hf : ContDiff ℝ ∞ f)
    (he : ∀ x, f (0,x) = x) :
    ∃ K : ℝ, ∀ b x, ‖b‖ ≤ 1 → ‖x‖ ≤ 1 → ‖f (b,x) - x‖ ≤ K * ‖b‖ := by
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Vec d × Vec d) 1) (isCompact_closedBall _ _)
  refine ⟨K,fun b x hb hx => ?_⟩
  have h := hK.dist_le_mul (b,x)
    (by simp [Metric.mem_closedBall,Prod.norm_def,hb,hx]) (0,x)
    (by simp [Metric.mem_closedBall,Prod.norm_def,hx])
  simpa [he,dist_eq_norm_sub,Prod.norm_def] using h

theorem stepBound_exists (G : Model d) : ∃ C : ℝ, G.StepBound C := by
  obtain ⟨K,hK⟩ := local_lip G.smooth_mul G.zero_mul
  have hsm : ContDiff ℝ ∞ (fun p : Vec d × Vec d => G.mul (G.inv p.1) p.2) :=
    G.smooth_mul.comp ((G.smooth_inv.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨J,hJ⟩ := local_lip hsm (by simp)
  refine ⟨max 1 (max K J), le_max_left _ _, ?_, ?_⟩
  · exact fun b x hb hx => (hK b x hb hx).trans
      (mul_le_mul_of_nonneg_right ((le_max_left K J).trans (le_max_right _ _)) (norm_nonneg _))
  · exact fun b x hb hx => (hJ b x hb hx).trans
      (mul_le_mul_of_nonneg_right ((le_max_right K J).trans (le_max_right _ _)) (norm_nonneg _))

variable {x y : Vec d} {S : Vec d → Prop} {r : ℝ}

lemma StepBound.short (h : G.StepBound C) (hc : G.Chain S 0 x r) (hr : C*r ≤ 1) :
    ‖x‖ ≤ C*r := by
  induction hc with
  | refl => simp
  | @step y r p b _ ih | @back y r p b _ ih =>
    have hC := h.pos
    have hr' : C*r ≤ 1 := (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (norm_nonneg b)) hC.le).trans hr
    have hy := ih hr'
    have hb : ‖b‖ ≤ 1 := calc
      _ ≤ C * ‖b‖ := le_mul_of_one_le_left (norm_nonneg _) h.one
      _ ≤ C * (r + ‖b‖) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p.nonneg) hC.le
      _ ≤ 1 := hr
    apply (norm_le_norm_sub_add _ y).trans
    rw [mul_add,add_comm (C*r)]
    first
    | exact add_le_add (h.forward b y hb (hy.trans hr')) hy
    | exact add_le_add (h.backward b y hb (hy.trans hr')) hy

lemma StepBound.chain (h : G.StepBound C) (hc : G.Chain S x y r) (hr : C*r ≤ 1) :
    ‖G.mul y (G.inv x)‖ ≤ C*r := by
  have hp := hc.translate (G.inv x)
  rw [G.mul_inv] at hp
  exact h.short hp hr

lemma isClosed_displacements (G : Model d) (x y : Vec d) :
    IsClosed {b | G.EquivMod (G.mul b x) y} := by
  have hc : Continuous (fun b => G.mul (G.inv (G.mul b x)) y) :=
    G.continuous_mul.comp ((G.continuous_inv.comp
      (G.continuous_mul.comp (continuous_id.prodMk continuous_const))).prodMk continuous_const)
  exact isClosed_integral.preimage hc

/-- Short quotient distances have a displacement, with no loss from
approximating the infimum by chains. -/
theorem StepBound.displacement (h : G.StepBound C) (hr : C * G.dist x y < 1) :
    ∃ b, G.EquivMod (G.mul b x) y ∧ ‖b‖ ≤ C * G.dist x y := by
  let s := Metric.closedBall (0 : Vec d) 1 ∩ {b | G.EquivMod (G.mul b x) y}
  have hs : IsCompact s := (isCompact_closedBall _ _).inter_right (G.isClosed_displacements x y)
  have aux (r : ℝ) (hc : r ∈ G.costs (fun _ => True) x y) (he : C * r ≤ 1) :
      ∃ b ∈ s, ‖b‖ ≤ C*r := by
    obtain ⟨u,hu,huy⟩ := hc
    have hm := h.chain hu he
    refine ⟨_,⟨?_,?_⟩,hm⟩
    · simpa [Metric.mem_closedBall] using hm.trans he
    · change G.EquivMod (G.mul (G.mul u (G.inv x)) x) y
      rwa [G.inv_mul_cancel_right]
  obtain ⟨r,hc,he⟩ := exists_lt_of_csInf_lt (G.costs_nonempty x y)
    ((lt_div_iff₀ h.pos).mpr (by rw [mul_comm]; exact hr))
  obtain ⟨b,hb,_⟩ := aux r hc (by rw [mul_comm]; exact ((lt_div_iff₀ h.pos).mp he).le)
  obtain ⟨z,hz,hmin⟩ := hs.exists_isMinOn ⟨b,hb⟩ continuous_norm.continuousOn
  refine ⟨z,hz.2,le_mul_inf (G.costs_nonempty x y) h.pos.le ?_⟩
  intro t ht
  rcases le_total (C*t) 1 with he'|he'
  · obtain ⟨u,hu,hle⟩ := aux t ht he'
    exact (hmin hu).trans hle
  · exact (show ‖z‖ ≤ 1 by simpa [Metric.mem_closedBall] using hz.1).trans he'

theorem dist_eq_zero_iff (G : Model d) (x y : Vec d) : G.dist x y = 0 ↔ G.EquivMod x y := by
  refine ⟨fun he => ?_,G.dist_zero⟩
  obtain ⟨C,hC⟩ := G.stepBound_exists
  obtain ⟨b,hb,hle⟩ := hC.displacement (x := x) (y := y) (by simp [he])
  have hz : b = 0 := norm_le_zero_iff.mp (by simpa [he] using hle)
  simpa [hz] using hb

lemma groupDist_nonneg (G : Model d) (x y : Vec d) : 0 ≤ G.groupDist x y :=
  Real.sInf_nonneg (fun _ h => Chain.nonneg h)

lemma groupDist_symm (G : Model d) (x y : Vec d) : G.groupDist x y = G.groupDist y x :=
  congrArg sInf (Set.ext (fun _ => ⟨Chain.symm,Chain.symm⟩))

lemma groupDist_triangle (G : Model d) (x y z : Vec d) :
    G.groupDist x z ≤ G.groupDist x y + G.groupDist y z := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (G.chain_exists x y)
  intro a ha
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  exact le_csInf (G.chain_exists y z) (fun b hb =>
    sub_le_iff_le_add'.mpr (G.groupDist_le (Chain.append ha hb)))

lemma groupDist_displacement (G : Model d) (x y : Vec d) :
    G.groupDist x y ≤ ‖G.mul y (G.inv x)‖ := by
  have hc := Chain.single (S := fun _ => True) G x (b := G.mul y (G.inv x)) trivial
  rw [G.inv_mul_cancel_right] at hc
  exact G.groupDist_le hc

lemma StepBound.groupDist (h : G.StepBound C) (hr : C * G.groupDist x y < 1) :
    ‖G.mul y (G.inv x)‖ ≤ C * G.groupDist x y := by
  obtain ⟨r,hc,he⟩ := exists_lt_of_csInf_lt (G.chain_exists x y)
    ((lt_div_iff₀ h.pos).mpr (by rw [mul_comm]; exact hr))
  have hle := h.chain hc (by rw [mul_comm]; exact ((lt_div_iff₀ h.pos).mp he).le)
  refine le_mul_inf (G.chain_exists x y) h.pos.le ?_
  intro t ht
  rcases le_total t r with htr|htr
  · exact h.chain ht (by rw [mul_comm]; exact ((lt_div_iff₀ h.pos).mp (htr.trans_lt he)).le)
  exact hle.trans (mul_le_mul_of_nonneg_left htr h.pos.le)

lemma groupDist_eq_zero_iff (G : Model d) (x y : Vec d) : G.groupDist x y = 0 ↔ x = y := by
  constructor
  · intro he
    obtain ⟨C,hC⟩ := G.stepBound_exists
    have hb := hC.groupDist (x := x) (y := y) (by simp [he])
    have hz : G.mul y (G.inv x) = 0 := norm_le_zero_iff.mp (by simpa [he] using hb)
    simpa using congrArg G.inv (G.inv_unique hz).symm
  · rintro rfl
    exact le_antisymm (G.groupDist_le (.refl _)) (G.groupDist_nonneg _ _)

variable (G)

def qdist : G.Space → G.Space → ℝ :=
  Quotient.lift₂ (fun x y : G.Point => G.dist x y)
    (fun _ _ _ _ hx hy => G.dist_congr (QuotientGroup.leftRel_apply.mp hx)
      (QuotientGroup.leftRel_apply.mp hy))

@[simp] lemma qdist_project (x y : Vec d) : G.qdist (G.project x) (G.project y) = G.dist x y := rfl

lemma qdist_open (s : Set G.Space) : IsOpen s ↔
    ∀ x ∈ s, ∃ ε > (0 : ℝ), ∀ y, G.qdist x y < ε → y ∈ s := by
  constructor
  · intro hs p hp
    obtain ⟨x,rfl⟩ := G.project_surjective p
    have hf : Continuous (fun b => G.project (G.mul b x)) :=
      G.project_continuous.comp (G.continuous_mul.comp (continuous_id.prodMk continuous_const))
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (hs.preimage hf) 0 (by simpa)
    obtain ⟨C,hC⟩ := G.stepBound_exists
    refine ⟨min r 1 / C, div_pos (lt_min hr zero_lt_one) hC.pos, ?_⟩
    intro q hq
    obtain ⟨y,rfl⟩ := G.project_surjective q
    rw [qdist_project,lt_div_iff₀ hC.pos,mul_comm,lt_min_iff] at hq
    obtain ⟨b,hb,hb'⟩ := hC.displacement hq.2
    rw [← G.project_eq.mpr hb]
    exact hball (by simpa [Metric.mem_ball] using hb'.trans_lt hq.1)
  · intro hs
    change IsOpen (G.project ⁻¹' s)
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨r,hr,hr'⟩ := hs (G.project x) hx
    have hf : Continuous (fun y => ‖G.mul y (G.inv x)‖) :=
      (G.continuous_mul.comp (continuous_id.prodMk continuous_const)).norm
    refine ⟨{y | ‖G.mul y (G.inv x)‖ < r},fun y hy => ?_, isOpen_lt hf continuous_const, ?_⟩
    · exact hr' (G.project y) ((G.dist_displacement x y).trans_lt hy)
    · simpa using hr

/-- The existing quotient topology agrees with the chain metric. -/
instance quotientMetric : MetricSpace G.Space := by
  refine MetricSpace.ofDistTopology G.qdist ?_ ?_ ?_ G.qdist_open ?_
  · intro x
    obtain ⟨x,rfl⟩ := G.project_surjective x
    exact G.dist_self x
  · intro x y
    obtain ⟨x,rfl⟩ := G.project_surjective x
    obtain ⟨y,rfl⟩ := G.project_surjective y
    exact G.dist_symm x y
  · intro x y z
    obtain ⟨x,rfl⟩ := G.project_surjective x
    obtain ⟨y,rfl⟩ := G.project_surjective y
    obtain ⟨z,rfl⟩ := G.project_surjective z
    exact G.dist_triangle x y z
  · intro x y
    obtain ⟨x,rfl⟩ := G.project_surjective x
    obtain ⟨y,rfl⟩ := G.project_surjective y
    exact fun h => G.project_eq.mpr ((G.dist_eq_zero_iff x y).mp h)

@[simp] lemma dist_project (x y : Vec d) : Dist.dist (G.project x) (G.project y) = G.dist x y := rfl

#print axioms StepBound.displacement
#print axioms dist_eq_zero_iff
#print axioms groupDist_eq_zero_iff
#print axioms quotientMetric
end Cyclic.Orders.Nil.Model
