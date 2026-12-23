import OrdersMalcevDefs

/-! Both cost formulas are preserved by a group isomorphism that
identifies the lattice, the chart and the parametrized generators.
No normality of either lattice is required. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev
open scoped NNReal
set_option autoImplicit false
variable {d : ℕ} {J H : Type} [Group J] [Group H]

def Frame.PullLip (P : Frame d H) (L : ℝ≥0) (F : H ⧸ P.lattice → ℂ) : Prop :=
  (∀ x y : H, ‖F (QuotientGroup.mk x) - F (QuotientGroup.mk y)‖ ≤
    (L:ℝ) * Paper.chain P.lattice P.chart.symm x y) ∨
  (∀ x y : H, ‖F (QuotientGroup.mk x) - F (QuotientGroup.mk y)‖ ≤
    (L:ℝ) * Paper.word P.lattice P.axis x y)

namespace Transport
variable {Λ : Subgroup J} {Γ : Subgroup H} (e : J ≃* H)
  (hl : ∀ x, e x ∈ Γ ↔ x ∈ Λ)
  {σ : H → Vec d} {τ : J → Vec d} (hc : ∀ x, σ (e x) = τ x)

def quotient : (J ⧸ Λ) ≃ (H ⧸ Γ) :=
  Quotient.congr e.toEquiv fun x y => by
    rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply]
    change x⁻¹*y ∈ Λ ↔ (e x)⁻¹ * e y ∈ Γ
    rw [← map_inv,← map_mul,hl]

lemma quotient_mk (x : J) :
    quotient e hl (QuotientGroup.mk x) = QuotientGroup.mk (e x) := rfl

include hl in
lemma class_iff (x y : J) :
    (QuotientGroup.mk (e x) : H ⧸ Γ) = QuotientGroup.mk (e y) ↔
      (QuotientGroup.mk x : J ⧸ Λ) = QuotientGroup.mk y :=
  by rw [QuotientGroup.eq,QuotientGroup.eq,← map_inv,← map_mul,hl]

include hc in
lemma cost (x y : J) : Paper.cost σ (e x) (e y) = Paper.cost τ x y := by
  rw [Paper.cost,Paper.cost,← map_inv,← map_inv,← map_mul,← map_mul,hc,hc]

include hc in
lemma walk {x y : J} {r : ℝ} (hw : Paper.Walk τ x y r) :
    Paper.Walk σ (e x) (e y) r := by
  induction hw with
  | refl => exact .refl _
  | next _ z ih =>
    rw [← cost e hc]
    exact ih.next (e z)

include hc in
lemma walk_iff (x y : J) (r : ℝ) :
    Paper.Walk σ (e x) (e y) r ↔ Paper.Walk τ x y r := by
  have h : ∀ a, τ (e.symm a) = σ a := by
    intro a
    rw [← hc,e.apply_symm_apply]
  exact ⟨fun ht => by simpa only [e.symm_apply_apply] using walk e.symm h ht,walk e hc⟩

include hl hc in
theorem chain (x y : J) :
    Paper.chain Γ σ (e x) (e y) = Paper.chain Λ τ x y := by
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨a,b,ha,hb,hw⟩
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective b
    exact ⟨u,v,(class_iff e hl _ _).mp ha,(class_iff e hl _ _).mp hb,
      (walk_iff e hc _ _ _).mp hw⟩
  rintro ⟨u,v,hu,hv,hw⟩
  exact ⟨e u,e v,(class_iff e hl _ _).mpr hu,(class_iff e hl _ _).mpr hv,walk e hc hw⟩

include hl in
theorem word {γ : Fin d → Multiplicative ℝ →* H} {δ : Fin d → Multiplicative ℝ →* J}
    (h : ∀ i t, e (δ i (Multiplicative.ofAdd t)) = γ i (Multiplicative.ofAdd t)) (x y : J) :
    Paper.word Γ γ (e x) (e y) = Paper.word Λ δ x y := by
  have hlet : (e ∘ Paper.letter δ) = Paper.letter γ :=
    funext fun it => h it.1 it.2
  have hprod (l : List (Fin d × ℝ)) :
      e ((l.map (Paper.letter δ)).prod * x) = (l.map (Paper.letter γ)).prod * e x := by
    rw [map_mul,map_list_prod,List.map_map,hlet]
  unfold Paper.word
  apply congrArg sInf
  ext r
  simp only [Set.mem_ofPred_eq,← hprod,class_iff e hl]

#print axioms quotient
#print axioms chain
#print axioms word
end Transport
end Cyclic.Orders.Nil.Malcev
end
