import CoordCube
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Analysis.Normed.Group.Int

/-! The Lie group, filtration and cocompact lattice of a coordinate model. -/
noncomputable section
namespace Cyclic.Coord
open scoped Manifold ContDiff commutatorElement
set_option autoImplicit false
variable {d : ℕ}

lemma abs_coord_le (x : Vec d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

lemma norm_axis (i : Fin d) (t : ℝ) : ‖axis i t‖ = |t| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg t)).mpr ?_) ?_
  · intro j
    by_cases h : j = i <;> simp [axis,h]
  · simpa only [axis_self] using abs_coord_le (axis i t) i

lemma integral_small {x : Vec d} (hx : integral x) (h : ‖x‖ < 1) : x = 0 := by
  ext i
  obtain ⟨z,hz⟩ := hx i
  have hi := (abs_coord_le x i).trans_lt h
  rw [hz,abs_lt] at hi
  have h1 : (-1 : ℤ) < z := by exact_mod_cast hi.1
  have h2 : z < 1 := by exact_mod_cast hi.2
  simp [hz,show z = 0 by omega]

lemma isClosed_integral : IsClosed {x : Vec d | integral x} := by
  unfold integral
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  have h := Int.isClosedEmbedding_coe_real.isClosed_range.preimage
    (continuous_apply i : Continuous (fun x : Vec d => x i))
  simpa only [Set.preimage,Set.mem_range,eq_comm] using h

def InBox (x : Vec d) : Prop := ∀ i, 0 ≤ x i ∧ x i < 1

lemma InBox.norm_le {x : Vec d} (h : InBox x) : ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
  simpa [Real.norm_eq_abs,abs_of_nonneg (h i).1] using (h i).2.le

namespace Model
variable (G : Model d)

theorem fundamental (x : Vec d) : ∃ y, G.EquivMod x y ∧ InBox y := by
  have aux (n : ℕ) : ∃ y, G.EquivMod x y ∧ ∀ i, G.w i < n → 0 ≤ y i ∧ y i < 1 := by
    induction n with
    | zero => exact ⟨x,.refl _,fun _ h => by omega⟩
    | succ n ih =>
      obtain ⟨y,he,hy⟩ := ih
      let b : Vec d := fun i => if G.w i = n then ↑(-⌊y i⌋) else 0
      have hb : integral b := by
        intro i
        by_cases h : G.w i = n
        · exact ⟨-⌊y i⌋, if_pos h⟩
        exact ⟨0,by simp [b,h]⟩
      have hl : G.level n b := fun i hi => if_neg hi.ne
      refine ⟨_,he.trans (G.equiv_mul hb y),fun i hi => ?_⟩
      rw [G.mul_low (G.level_one _) hl i (by omega)]
      by_cases h : G.w i = n
      · have e : y i + b i = Int.fract (y i) := by simp [b,h,Int.fract,sub_eq_add_neg]
        rw [e]
        exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
      simpa [b,h] using hy i (by omega)
  obtain ⟨y,he,hy⟩ := aux 4
  exact ⟨y,he,fun i => hy i (Nat.lt_succ_of_le (G.degree i))⟩

theorem box_unique {x y : Vec d} (hx : InBox x) (hy : InBox y) (h : G.EquivMod x y) :
    x = y := by
  obtain ⟨b,hb,rfl⟩ := equiv_iff.mp h
  have hl (n : ℕ) : G.level n b := by
    induction n with
    | zero => exact fun _ hi => by omega
    | succ n ih =>
      intro i hi
      have e := G.mul_low (G.level_one x) ih i (by omega)
      obtain ⟨z,hz⟩ := hb i
      have h1 : (-1 : ℝ) < z := by linarith [(hx i).2,(hy i).1]
      have h2 : (z : ℝ) < 1 := by linarith [(hx i).1,(hy i).2]
      have h1' : (-1 : ℤ) < z := by exact_mod_cast h1
      have h2' : z < 1 := by exact_mod_cast h2
      simp [hz,show z = 0 by omega]
  rw [G.level_four (hl 4),G.mul_zero]

lemma isClosed_level (n : ℕ) : IsClosed {x | G.level n x} := by
  unfold level
  rw [Set.ofPred_forall]
  refine isClosed_iInter (fun i => ?_)
  by_cases h : G.w i < n
  · simpa only [h, true_implies] using isClosed_eq (continuous_apply i : Continuous
      (fun x : Vec d => x i)) (continuous_const (y := (0 : ℝ)))
  simp [h]

lemma convex_level (n : ℕ) : Convex ℝ {x | G.level n x} := by
  intro x hx y hy a b _ _ _ i hi
  simp [hx i hi,hy i hi]

lemma connected_level (n : ℕ) : IsConnected {x | G.level n x} :=
  (G.convex_level n).isConnected ⟨0,G.level_zero n⟩

lemma smooth_mul : ContDiff ℝ ∞ (fun p : Vec d × Vec d => G.mul p.1 p.2) := by
  let D : Grading (Vec d × Vec d) := {
    deg := fun _ f => ContDiff ℝ ∞ f
    const := fun _ => contDiff_const
    mono := fun _ hf => hf
    add := fun hf hg => hf.add hg
    mul := fun hf hg => hf.mul hg }
  exact contDiff_pi.mpr (D.prod (G := G) (p := Prod.fst) (q := Prod.snd)
    (fun i => by change ContDiff ℝ ∞ (fun x : Vec d × Vec d => x.1 i); fun_prop)
    (fun i => by change ContDiff ℝ ∞ (fun x : Vec d × Vec d => x.2 i); fun_prop))

lemma smooth_inv : ContDiff ℝ ∞ G.inv := by
  let D : Grading (Vec d) := {
    deg := fun _ f => ContDiff ℝ ∞ f
    const := fun _ => contDiff_const
    mono := fun _ hf => hf
    add := fun hf hg => hf.add hg
    mul := fun hf hg => hf.mul hg }
  exact contDiff_pi.mpr (D.inv (G := G) (p := id) (fun i => contDiff_apply ℝ ℝ (n := ∞) i))

lemma continuous_mul : Continuous (fun p : Vec d × Vec d => G.mul p.1 p.2) :=
  G.smooth_mul.continuous

lemma continuous_inv : Continuous G.inv := G.smooth_inv.continuous

/-- A type alias to keep the multiplication law separate from the pointwise
operations of the vector space. The manifold chart is the identity. -/
def Point (_G : Model d) := Vec d

def ofVec : Vec d ≃ G.Point := Equiv.refl _

instance instGroup : Group G.Point where
  one := G.ofVec 0
  mul x y := G.ofVec (G.mul x y)
  inv x := G.ofVec (G.inv x)
  one_mul := G.zero_mul
  mul_one := G.mul_zero
  mul_assoc := G.assoc
  inv_mul_cancel := G.inv_mul

instance instTop : TopologicalSpace G.Point := inferInstanceAs (TopologicalSpace (Vec d))
instance instChart : ChartedSpace (Vec d) G.Point :=
  inferInstanceAs (ChartedSpace (Vec d) (Vec d))
instance instManifold : IsManifold 𝓘(ℝ,Vec d) ∞ G.Point :=
  inferInstanceAs (IsManifold 𝓘(ℝ,Vec d) ∞ (Vec d))

instance instLieGroup : LieGroup 𝓘(ℝ,Vec d) ∞ G.Point where
  contMDiff_mul := by
    have h : ContMDiff ((𝓘(ℝ,Vec d)).prod 𝓘(ℝ,Vec d)) 𝓘(ℝ,Vec d × Vec d) ∞
        (id : Vec d × Vec d → Vec d × Vec d) :=
      (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,contMDiff_snd⟩
    exact G.smooth_mul.contMDiff.comp h
  contMDiff_inv := G.smooth_inv.contMDiff

instance instTopGroup : IsTopologicalGroup G.Point :=
  topologicalGroup_of_lieGroup 𝓘(ℝ,Vec d) ∞
instance instT2 : T2Space G.Point := inferInstanceAs (T2Space (Vec d))
instance instSC : SecondCountableTopology G.Point :=
  inferInstanceAs (SecondCountableTopology (Vec d))
instance instConnected : ConnectedSpace G.Point := inferInstanceAs (ConnectedSpace (Vec d))
instance instSimplyConnected : SimplyConnectedSpace G.Point :=
  inferInstanceAs (SimplyConnectedSpace (Vec d))

def filtration (n : ℕ) : Subgroup G.Point where
  carrier := {x | G.level n x}
  one_mem' := G.level_zero n
  mul_mem' := G.level_mul
  inv_mem' := G.level_inv

lemma filtration_closed (n : ℕ) : IsClosed (G.filtration n : Set G.Point) := G.isClosed_level n
lemma filtration_connected (n : ℕ) : IsConnected (G.filtration n : Set G.Point) :=
  G.connected_level n

lemma filtration_antitone : Antitone G.filtration := fun _ _ h _ => G.level_mono h

@[simp] lemma filtration_one : G.filtration 1 = ⊤ := top_unique (fun x _ => G.level_one x)

@[simp] lemma filtration_zero : G.filtration 0 = ⊤ := by
  exact top_unique (by rw [← G.filtration_one]; exact G.filtration_antitone (by decide))

lemma filtration_end {n : ℕ} (hn : 4 ≤ n) : G.filtration n = ⊥ :=
  bot_unique (fun _ hx => Subgroup.mem_bot.mpr (G.level_four (G.level_mono hn hx)))

lemma comm_eq (x y : Vec d) : G.ofVec (G.comm x y) = ⁅G.ofVec x, G.ofVec y⁆ := by
  rw [comm, G.inv_prod, ← G.assoc, commutatorElement_def]
  rfl

lemma filtration_comm (m n : ℕ) : ⁅G.filtration m,G.filtration n⁆ ≤ G.filtration (m+n) := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  change ⁅G.ofVec (G.ofVec.symm x),G.ofVec (G.ofVec.symm y)⁆ ∈ _
  rw [← G.comm_eq]
  exact G.level_comm hx hy

instance filtration_normal (n : ℕ) : (G.filtration n).Normal where
  conj_mem x hx y := by
    have h : ⁅y,x⁆ ∈ G.filtration n :=
      G.filtration_antitone (show n ≤ 1+n by omega)
        (Subgroup.commutator_le.mp (G.filtration_comm 1 n) y (G.level_one y) x hx)
    simpa only [commutatorElement_def, _root_.mul_assoc, _root_.inv_mul_cancel,
      _root_.mul_one] using (G.filtration n).mul_mem h hx

lemma lower_bound (n : ℕ) :
    (⊤ : Subgroup G.Point).lowerCentralSeries n ≤ G.filtration (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    exact (Subgroup.commutator_mono ih G.filtration_one.ge).trans (G.filtration_comm _ _)

lemma lower_three : (⊤ : Subgroup G.Point).lowerCentralSeries 3 = ⊥ :=
  bot_unique ((G.lower_bound 3).trans (G.filtration_end le_rfl).le)

instance instNilpotent : Group.IsNilpotent G.Point :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨3,G.lower_three⟩

lemma class_le : Group.nilpotencyClass G.Point ≤ 3 :=
  Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp G.lower_three

def lattice : Subgroup G.Point where
  carrier := {x | integral (d := d) x}
  one_mem' := integral_zero
  mul_mem' := G.mul_integral
  inv_mem' := G.inv_integral

lemma lattice_closed : IsClosed (G.lattice : Set G.Point) := isClosed_integral

instance lattice_discrete : DiscreteTopology G.lattice := by
  change DiscreteTopology {x : Vec d // integral x}
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  refine isOpen_induced_iff.mpr
    ⟨Metric.ball x.val 1, Metric.isOpen_ball, ?_⟩
  ext y
  change Dist.dist y.val x.val < 1 ↔ y = x
  rw [dist_eq_norm_sub]
  constructor
  · intro h
    apply Subtype.ext
    exact sub_eq_zero.mp (integral_small (integral.sub y.property x.property) h)
  · rintro rfl
    simp

abbrev Space := G.Point ⧸ G.lattice
def project (x : Vec d) : G.Space := QuotientGroup.mk (G.ofVec x)

lemma project_eq {x y : Vec d} : G.project x = G.project y ↔ G.EquivMod x y :=
  QuotientGroup.eq

lemma project_surjective : Function.Surjective G.project :=
  QuotientGroup.mk_surjective (s := G.lattice)

lemma project_continuous : Continuous G.project :=
  QuotientGroup.continuous_mk (G := G.Point) (N := G.lattice)

lemma project_box : G.project '' Set.Icc (0 : Vec d) 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨x,rfl⟩ := G.project_surjective p
  obtain ⟨y,he,hy⟩ := G.fundamental x
  exact ⟨y, ⟨fun i => (hy i).1,fun i => (hy i).2.le⟩, G.project_eq.mpr he.symm⟩

instance compact_quotient : CompactSpace G.Space := by
  rw [← isCompact_univ_iff, ← G.project_box]
  exact isCompact_Icc.image G.project_continuous

end Model
#print axioms Model.fundamental
#print axioms Model.box_unique
#print axioms Model.instLieGroup
#print axioms Model.instSimplyConnected
#print axioms Model.filtration_comm
#print axioms Model.class_le
#print axioms Model.lattice_discrete
#print axioms Model.compact_quotient
end Cyclic.Coord
