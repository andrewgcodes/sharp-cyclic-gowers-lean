import U3CoordTest

/-!
# Literal product of the standard right quotients
The metric is imposed on the product at once. It is isometric to the compact
coordinate quotient, and is the infimum over lists of simultaneous increments
charged by the smaller of the two oriented sup norms.
-/
noncomputable section
namespace Cyclic.U3
open Coord
open scoped BigOperators NNReal
set_option autoImplicit false
variable {d N D : ℕ}

namespace H

def lattice (d : ℕ) : Subgroup (H d) where
  carrier := {x | x.Lattice}
  one_mem' := Lattice.one
  mul_mem' := Lattice.mul
  inv_mem' := Lattice.inv

abbrev X₁ := H 1 ⧸ lattice 1
abbrev X (d : ℕ) := Fin d → X₁

def project (x : H d) : X d := fun i => QuotientGroup.mk (x.block i)

lemma project_eq {x y : H d} : project x = project y ↔ x.EquivMod y := by
  constructor
  · intro he
    have hi (i : Fin d) : (x.block i)⁻¹*y.block i ∈ lattice 1 :=
      QuotientGroup.eq.mp (congrFun he i)
    have hl (i : Fin d) : Lattice ((x⁻¹*y).block i) := hi i
    exact ⟨fun i => (hl i).1 0,fun i => (hl i).2.1 0,fun i => (hl i).2.2 0⟩
  · intro h
    funext i
    exact QuotientGroup.eq.mpr (Lattice.block h i)

def assemble (x : Fin d → H 1) : H d :=
  ⟨fun i => (x i).s 0,fun i => (x i).t 0,fun i => (x i).z 0⟩

@[simp] lemma assemble_block (x : Fin d → H 1) (i : Fin d) : (assemble x).block i = x i := by
  ext j
  all_goals rw [Subsingleton.elim j (0 : Fin 1)]; rfl

def repr (x : X d) := assemble (fun i => (x i).out)
@[simp] lemma project_repr (x : X d) : project (repr x) = x := by
  funext i
  unfold project repr
  rw [assemble_block]
  exact Quotient.out_eq _

lemma repr_project (x : H d) : (repr (project x)).EquivMod x :=
  project_eq.mp (project_repr _)

/-- The packed product is a bijection on cosets. -/
def joint (d : ℕ) : X d ≃ (model d).Space := by
  let f := fun x : X d => (model d).project (repr x).pack
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    have he := project_eq.mpr ((equiv_pack _ _).mp ((model d).project_eq.mp h))
    simpa using he
  · intro y
    obtain ⟨v,rfl⟩ := (model d).project_surjective y
    refine ⟨project (read v),(model d).project_eq.mpr ?_⟩
    simpa only [pack_read] using (equiv_pack _ _).mpr (repr_project (read v))

instance xMetric (d : ℕ) : MetricSpace (X d) :=
  MetricSpace.induced (joint d) (joint d).injective inferInstance

def iso (d : ℕ) : X d ≃ᵢ (model d).Space :=
  ⟨joint d,fun _ _ => rfl⟩

instance xCompact (d : ℕ) : CompactSpace (X d) := (iso d).symm.toHomeomorph.compactSpace

@[simp] lemma dist_project (x y : H d) :
    Dist.dist (project x) (project y) = x.dist y :=
  dist_congr (repr_project x) (repr_project y)

def charge (b : H d) := min ‖b‖ ‖b⁻¹‖

lemma charge_nonneg (b : H d) : 0 ≤ charge b := le_min b.nonneg b⁻¹.nonneg

lemma dist_charge (b x : H d) : dist x (b*x) ≤ charge b := by
  refine le_min (dist_step b x) ?_
  simpa [dist_comm x (b*x)] using dist_step b⁻¹ (b*x)

lemma word_bound (l : List (H d)) (x : H d) : dist x (l.prod*x) ≤ (l.map charge).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.prod_cons,List.map_cons,List.sum_cons,mul_assoc,add_comm]
    exact (dist_triangle _ (l.prod*x) _).trans (add_le_add ih (dist_charge _ _))

def costs (x y : H d) := {r : ℝ | ∃ l : List (H d),
  project (l.prod*x) = project y ∧ (l.map charge).sum = r}

lemma chain_word {u v : Vec (3*d)} {r : ℝ}
    (h : (model d).Chain (fun _ => True) u v r) :
    ∃ l : List (H d), l.prod * read u = read v ∧ (l.map charge).sum ≤ r := by
  induction h with
  | refl => exact ⟨[],by simp,by simp⟩
  | @step v r _ b _ ih =>
    obtain ⟨l,he,hle⟩ := ih
    refine ⟨read b :: l,?_,?_⟩
    · rw [List.prod_cons,mul_assoc,he,read_mul]
    rw [List.map_cons,List.sum_cons,add_comm]
    exact add_le_add hle ((min_le_left _ _).trans_eq (norm_read _))
  | @back v r _ b _ ih =>
    obtain ⟨l,he,hle⟩ := ih
    refine ⟨(read b)⁻¹ :: l,?_,?_⟩
    · rw [List.prod_cons,mul_assoc,he,read_mul,read_inv]
    rw [List.map_cons,List.sum_cons,add_comm]
    exact add_le_add hle (by unfold charge; rw [inv_inv]; exact (min_le_right _ _).trans_eq (norm_read b))

theorem chain_formula (x y : H d) :
    Dist.dist (project x) (project y) = sInf (costs x y) := by
  have he : y*x⁻¹*x = y := by group
  have hn : (costs x y).Nonempty :=
    ⟨_,[y*x⁻¹],by simp [he],rfl⟩
  have h (r : ℝ) (hr : r ∈ costs x y) : dist x y ≤ r := by
    obtain ⟨l,hl,rfl⟩ := hr
    rw [← dist_congr (.refl x) (project_eq.mp hl)]
    exact word_bound l x
  have hb : BddBelow (costs x y) := ⟨_,fun _ => h _⟩
  rw [dist_project]
  refine le_antisymm (le_csInf hn h) (le_csInf ((model d).costs_nonempty x.pack y.pack) ?_)
  rintro r ⟨v,hv,hy⟩
  obtain ⟨l,he',hl⟩ := chain_word hv
  rw [read_pack] at he'
  have e : project (l.prod*x) = project y := by
    rw [he',project_eq]
    simpa only [read_pack] using equiv_read.mpr hy
  exact (csInf_le hb ⟨l,e,rfl⟩).trans hl

lemma Decoder.quotient {F : H d → ℂ} {A L : ℝ} (h : Decoder A L F) (hL : 0 ≤ L) :
    ∃ G : X d → ℂ, (∀ x, G (project x) = F x) ∧
      (∀ x, ‖G x‖ ≤ A) ∧ LipschitzWith ⟨L,hL⟩ G := by
  refine ⟨fun x => F (repr x),fun x => h.eq (repr_project x),fun x => h.1 _,
    lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  rw [dist_eq_norm_sub]
  exact h.2 _ _

end H

/-- The same periodic generator and normalized test, viewed on the literal
product of the standard three-dimensional Heisenberg quotients. -/
theorem Target.quotient [NeZero N] {f : ZMod N → ℂ} {η : ℝ} (h : Target D η f) :
    ∃ d ≤ D, ∃ g : H d, g^N ∈ H.lattice d ∧
      ∃ F : (Fin d → H.X₁) → ℂ, ∃ A L : ℝ≥0, A+L ≤ 1 ∧
        (∀ x, ‖F x‖ ≤ A) ∧ LipschitzWith L F ∧
        η ≤ ‖𝔼 n, f n * F (H.project (g ^ n.val))‖ := by
  obtain ⟨d,hd,g,hg,F,A,L,hA,hL,hs,hF,hc⟩ := h
  obtain ⟨G,he,ha,hl⟩ := hF.quotient hL
  exact ⟨d,hd,g,hg,G,⟨A,hA⟩,⟨L,hL⟩,hs,ha,hl,by simpa only [he,H.orbit] using hc⟩

theorem Target.standard [NeZero N] {f : ZMod N → ℂ} {η : ℝ} (h : Target D η f) :
    ∃ d ≤ D, ∃ g : Fin d → H 1, (∀ i, (g i)^N ∈ H.lattice 1) ∧
      ∃ F : (Fin d → H.X₁) → ℂ, ∃ A L : ℝ≥0, A+L ≤ 1 ∧
        (∀ x, ‖F x‖ ≤ A) ∧ LipschitzWith L F ∧
        η ≤ ‖𝔼 n, f n * F (fun i => QuotientGroup.mk ((g i) ^ n.val))‖ := by
  obtain ⟨d,hd,g,hg,F,A,L,hs,ha,hl,hc⟩ := h.quotient
  refine ⟨d,hd,g.block,fun i => ?_,F,A,L,hs,ha,hl,?_⟩
  · rw [← H.pow_block]; exact H.Lattice.block hg i
  simpa only [← H.pow_block] using! hc

#print axioms H.chain_formula
#print axioms H.xCompact
#print axioms Target.quotient
#print axioms Target.standard
end Cyclic.U3
