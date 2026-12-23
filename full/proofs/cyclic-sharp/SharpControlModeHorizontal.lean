import SharpControlModeNormal

/-! Active and retained passive projections, with rational lifts in
the original horizontal coordinates. -/
noncomputable section
namespace Cyclic.Sharp.Vertical.SparseChart
open Coord Finset Module
open Transfer (RatVec Weighted IsQ)
set_option autoImplicit false
variable {d k : ℕ} (G : Model d) (χ : Z (count G 3))
  (U : Split (M G χ)) {Tf : Submodule ℚ (VecQ (count G 1))}
  (P : PassiveProjection G χ Tf k)

lemma rat_as_Q {m : ℕ} {x : Vec m} (hx : RatVec x) : ∃ y, x = realQ y := by
  choose a ha using hx
  exact ⟨a,funext ha⟩

lemma axis_as_Z {m : ℕ} (i : Fin m) : axis i 1 = Split.cast (Pi.single i 1) := by
  ext j
  by_cases h : j = i <;> simp [axis,Split.cast,h]

lemma weighted_linear (L : Horiz G →ₗ[ℝ] Vec k)
    (hL : ∀ i, RatVec (L (axis i 1))) (j : Fin k) :
    Weighted G.w 1 (fun g => L (part G 1 g) j) := by
  choose a ha using fun i => hL i j
  have he : (fun g => L (part G 1 g) j) = fun g => ∑ i, (a i:ℝ) * part G 1 g i := by
    funext g
    rw [Transfer.linear_expansion]
    simp only [Resolution.dot,ha]
  rw [he]
  exact Weighted.sum (s := univ) (p := fun i g => (a i:ℝ)*part G 1 g i)
    (fun i _ => (weighted_part G 1 i).scale _)

def active : Horiz G →ₗ[ℝ] Vec (M G χ).rank :=
  (LinearMap.fst ℝ _ _).comp U.realEquiv.toLinearMap

def sectionMap : Vec (M G χ).rank →ₗ[ℝ] Vec d :=
  (lift G 1).comp (U.realEquiv.symm.toLinearMap.comp (LinearMap.inl ℝ _ _))

def passive : Horiz G →ₗ[ℝ] Vec k := P.pr.comp (passPart G χ U)

lemma section_expr (u : Vec (M G χ).rank) :
    sectionMap G χ U u = s G (U.realEquiv.symm (u,0)) := rfl

lemma section_rat (j : Fin (M G χ).rank) :
    RatVec (sectionMap G χ U (axis j 1)) := by
  rw [section_expr,axis_as_Z]
  have he := U.real_cast_symm (Pi.single j 1) 0
  rw [Split.cast_zero] at he
  rw [he]
  exact Transfer.rat_int (integral_lift G 1 (integral_realZ _))

lemma section_active (u : Vec (M G χ).rank) :
    active G χ U (part G 1 (sectionMap G χ U u)) = u := by
  rw [section_expr,s,part_lift]
  exact congrArg Prod.fst (U.realEquiv.apply_symm_apply (u,0))

lemma section_passive (u : Vec (M G χ).rank) :
    passive G χ U P (part G 1 (sectionMap G χ U u)) = 0 := by
  rw [section_expr,s,part_lift]
  simp [passive,passPart]
  exact (congrArg P.pr (map_zero U.realEquiv.symm)).trans (map_zero _)

lemma weighted_active (i : Fin (M G χ).rank) :
    Weighted G.w 1 (fun g => active G χ U (part G 1 g) i) := by
  apply weighted_linear
  intro j
  change RatVec (U.realEquiv (axis j 1)).1
  rw [axis_as_Z,U.real_cast]
  exact Transfer.rat_int (integral_realZ _)

lemma weighted_passive (i : Fin k) :
    Weighted G.w 1 (fun g => passive G χ U P (part G 1 g) i) := by
  apply weighted_linear
  intro j
  have h : Transfer.RatVec (passPart G χ U (axis j 1)) := by
    change RatVec (U.realEquiv.symm (0,(U.realEquiv (axis j 1)).2))
    rw [axis_as_Z,U.real_cast]
    rw [← Split.cast_zero,U.real_cast_symm]
    exact Transfer.rat_int (integral_realZ _)
  obtain ⟨z,hz⟩ := rat_as_Q h
  obtain ⟨w,hw⟩ := P.pr_rat z
  change RatVec (P.pr (passPart G χ U (axis j 1)))
  rw [hz,hw]
  exact fun i => ⟨_,rfl⟩

lemma active_iff (u : Horiz G) : active G χ U u = 0 ↔ u ∈ kernel G χ := by
  constructor
  · intro hu
    have h : actPart G χ U u = 0 := by
      change U.realEquiv.symm (active G χ U u,0) = 0
      rw [hu]
      exact map_zero _
    have he := splitParts G χ U u
    rw [h,zero_add] at he
    exact he ▸ pass_mem G χ U u
  intro hu
  have h := congrArg U.realEquiv (act_of_mem G χ U hu)
  change U.realEquiv (U.realEquiv.symm (active G χ U u,0)) = _ at h
  rw [U.realEquiv.apply_symm_apply,map_zero] at h
  exact congrArg Prod.fst h

lemma passive_eq {u : Horiz G} (hu : u ∈ kernel G χ) :
    passive G χ U P u = P.pr u := by
  rw [passive,LinearMap.comp_apply,pass_of_mem G χ U hu]

lemma passive_iff {u : Horiz G} (hu : u ∈ kernel G χ) :
    passive G χ U P u = 0 ↔ u ∈ realSpace Tf := by
  rw [passive_eq G χ U P hu]
  refine ⟨fun h => ?_,P.vanishes _⟩
  simpa only [h,map_zero,sub_zero] using P.residual u hu

def horizontalLift (i : Fin k) := s G (P.lift (axis i 1))

lemma lift_rational (i : Fin k) : RatVec (horizontalLift G χ P i) := by
  obtain ⟨z,hz⟩ := rat_as_Q (Transfer.axis_rat i)
  obtain ⟨w,hw⟩ := P.lift_rat z
  rw [horizontalLift,hz,hw]
  exact rational_lift G (k := 1) (fun j => ⟨w j,rfl⟩)

lemma lift_active (i : Fin k) : active G χ U (part G 1 (horizontalLift G χ P i)) = 0 := by
  rw [horizontalLift,s,part_lift,active_iff]
  exact P.in_kernel _

lemma lift_passive (i : Fin k) :
    passive G χ U P (part G 1 (horizontalLift G χ P i)) = axis i 1 := by
  rw [horizontalLift,s,part_lift,passive_eq G χ U P (P.in_kernel _),P.right]

#print axioms weighted_active
#print axioms weighted_passive
#print axioms active_iff
#print axioms passive_iff
end Cyclic.Sharp.Vertical.SparseChart
