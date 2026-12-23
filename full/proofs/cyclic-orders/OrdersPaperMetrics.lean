import OrdersPaperBasis

/-! The chain formula charges the smaller of the two orientations
at each step. The word formula counts the absolute times of the
one-parameter subgroups. Both allow arbitrary lattice representatives. -/
noncomputable section
namespace Cyclic.Orders.Nil
set_option autoImplicit false
variable {d : ℕ} {H : Type*} [Group H]

namespace Paper

def cost (σ : H → Vec d) (x y : H) : ℝ :=
  min ‖σ (y*x⁻¹)‖ ‖σ (x*y⁻¹)‖

inductive Walk (σ : H → Vec d) : H → H → ℝ → Prop
  | refl (x : H) : Walk σ x x 0
  | next {x y : H} {r : ℝ} (h : Walk σ x y r) (z : H) : Walk σ x z (r + cost σ y z)

def chain (Γ : Subgroup H) (σ : H → Vec d) (x y : H) : ℝ :=
  sInf {r | ∃ a b, (QuotientGroup.mk a : H ⧸ Γ) = QuotientGroup.mk x ∧
    (QuotientGroup.mk b : H ⧸ Γ) = QuotientGroup.mk y ∧ Walk σ a b r}

def letter (γ : Fin d → Multiplicative ℝ →* H) (it : Fin d × ℝ) : H :=
  γ it.1 (Multiplicative.ofAdd it.2)

def word (Γ : Subgroup H) (γ : Fin d → Multiplicative ℝ →* H) (x y : H) : ℝ :=
  sInf {r | ∃ l : List (Fin d × ℝ),
    (QuotientGroup.mk ((l.map (letter γ)).prod * x) : H ⧸ Γ) = QuotientGroup.mk y ∧
    (l.map Model.charge).sum = r}

lemma cost_neg (σ : H → Vec d) : cost (-σ) = cost σ := by
  funext x y
  simp [cost]

lemma walk_neg (σ : H → Vec d) (x y : H) (r : ℝ) :
    Walk (-σ) x y r ↔ Walk σ x y r := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | next _ z ih => rw [cost_neg]; exact ih.next z
  · intro h
    induction h with
    | refl => exact .refl _
    | next _ z ih => rw [← cost_neg σ]; exact ih.next z

lemma chain_neg (Γ : Subgroup H) (σ : H → Vec d) : chain Γ (-σ) = chain Γ σ := by
  funext x y
  simp only [chain,walk_neg]

lemma word_reparam (Γ : Subgroup H) {γ δ : Fin d → Multiplicative ℝ →* H}
    (h : ∀ i t, γ i (Multiplicative.ofAdd t) = δ i (Multiplicative.ofAdd (-t))) :
    word Γ γ = word Γ δ := by
  let flip := fun it : Fin d × ℝ => (it.1, -it.2)
  have hh (α β : Fin d → Multiplicative ℝ →* H)
      (e : ∀ i t, α i (Multiplicative.ofAdd t) = β i (Multiplicative.ofAdd (-t)))
      (l : List (Fin d × ℝ)) :
      (l.map flip).map (letter β) = l.map (letter α) ∧
      (l.map flip).map Model.charge = l.map Model.charge := by
    rw [List.map_map,List.map_map]
    exact ⟨congrArg (fun f => l.map f) (funext fun it => (e it.1 it.2).symm),
      congrArg (fun f => l.map f) (funext fun it => abs_neg it.2)⟩
  funext x y
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨l,he,hr⟩
    obtain ⟨ha,hb⟩ := hh γ δ h l
    exact ⟨l.map flip,by rwa [ha],by rwa [hb]⟩
  · rintro ⟨l,he,hr⟩
    obtain ⟨ha,hb⟩ := hh δ γ (fun i t => by rw [h,neg_neg]) l
    exact ⟨l.map flip,by rwa [ha],by rwa [hb]⟩

end Paper

namespace Model
variable (G : Model d)

lemma walk_le {x y : G.Point} {r : ℝ} (h : Paper.Walk G.ofVec.symm x y r) :
    Dist.dist (QuotientGroup.mk x : G.Space) (QuotientGroup.mk y) ≤ r := by
  induction h with
  | refl => exact (_root_.dist_self _).le
  | @next y r _ z ih =>
    refine (_root_.dist_triangle _ (QuotientGroup.mk y) _).trans (add_le_add ih ?_)
    exact le_min (G.dist_displacement y z)
      (by rw [dist_comm]; exact G.dist_displacement z y)

lemma walk_of_chain {x y : Vec d} {r : ℝ} (h : G.Chain (fun _ => True) x y r) :
    ∃ t, Paper.Walk G.ofVec.symm (G.ofVec x) (G.ofVec y) t ∧ t ≤ r := by
  induction h with
  | refl => exact ⟨_,.refl _,le_rfl⟩
  | @step y r _ b _ ih =>
    obtain ⟨t,ht,hle⟩ := ih
    refine ⟨_,ht.next (G.ofVec b * G.ofVec y), add_le_add hle ?_⟩
    exact (min_le_left _ _).trans (by rw [_root_.mul_inv_cancel_right]; exact le_rfl)
  | @back y r _ b _ ih =>
    obtain ⟨t,ht,hle⟩ := ih
    refine ⟨_,ht.next ((G.ofVec b)⁻¹ * G.ofVec y), add_le_add hle ?_⟩
    exact (min_le_right _ _).trans (by
      rw [mul_inv_rev,_root_.inv_inv,_root_.mul_inv_cancel_left]; exact le_rfl)

lemma chain_formula (x y : G.Point) :
    Paper.chain G.lattice G.ofVec.symm x y =
      Dist.dist (QuotientGroup.mk x : G.Space) (QuotientGroup.mk y) := by
  let R := {r | ∃ a b, (QuotientGroup.mk a : G.Space) = QuotientGroup.mk x ∧
    (QuotientGroup.mk b : G.Space) = QuotientGroup.mk y ∧ Paper.Walk G.ofVec.symm a b r}
  have lb : ∀ t ∈ R, Dist.dist (QuotientGroup.mk x : G.Space) (QuotientGroup.mk y) ≤ t := by
    rintro t ⟨a,b,ha,hb,h⟩
    rw [← ha,← hb]
    exact G.walk_le h
  have upper (r) (hr : r ∈ G.costs (fun _ => True) x y) : ∃ t ∈ R, t ≤ r := by
    obtain ⟨z,hz,he⟩ := hr
    obtain ⟨t,h,ht⟩ := G.walk_of_chain hz
    exact ⟨t,⟨x,G.ofVec z,rfl,G.project_eq.mpr he,h⟩,ht⟩
  apply le_antisymm
  · apply le_csInf (G.costs_nonempty x y)
    intro r hr
    obtain ⟨t,ht,hle⟩ := upper r hr
    exact (csInf_le (s := R) ⟨_,lb⟩ ht).trans hle
  · obtain ⟨r,hr⟩ := G.costs_nonempty x y
    obtain ⟨t,ht,_⟩ := upper r hr
    exact le_csInf (s := R) ⟨t,ht⟩ lb

lemma paper_chain (x y : G.Point) :
    Paper.chain G.lattice G.paperChart.symm x y =
      Dist.dist (QuotientGroup.mk x : G.Space) (QuotientGroup.mk y) := by
  change Paper.chain G.lattice (-⇑G.ofVec.symm) x y = _
  rw [Paper.chain_neg,chain_formula]

lemma paper_word (x y : G.Point) :
    Paper.word G.lattice G.paperAxis x y =
      G.qword (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  rw [Paper.word_reparam (δ := G.generator) G.lattice (fun _ _ => rfl)]
  exact (G.qword_formula x y).symm

#print axioms paper_chain
#print axioms paper_word
end Model
end Cyclic.Orders.Nil
end
