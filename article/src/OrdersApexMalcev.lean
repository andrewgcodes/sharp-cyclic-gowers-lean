import OrdersApexMalcevTransport
import OrdersMalcevModel

/-! Transfer along the original ordered chart. The two quotient
distances agree separately, and the pullback takes exactly the
prescribed values at the corresponding representatives. -/
noncomputable section
namespace Cyclic.Orders.Nil.Malcev.Frame
open scoped NNReal
set_option autoImplicit false
variable {d : ℕ} {H : Type} [Group H] (P : Frame d H) (h : P.Law)

def quotientIso : (P.model h).Space ≃ (H ⧸ P.lattice) :=
  Transport.quotient (P.iso h) (P.iso_lattice h)

theorem quotientIso_mk (x : (P.model h).Point) :
    P.quotientIso h (QuotientGroup.mk x) = QuotientGroup.mk (P.iso h x) := rfl

theorem chain_eq (x y : (P.model h).Point) :
    Paper.chain P.lattice P.chart.symm (P.iso h x) (P.iso h y) =
      Dist.dist (QuotientGroup.mk x : (P.model h).Space) (QuotientGroup.mk y) := by
  have he (z : (P.model h).Point) :
      P.chart.symm (P.iso h z) = (P.model h).ofVec.symm z :=
    P.chart.symm_apply_apply _
  exact (Transport.chain (P.iso h) (P.iso_lattice h) he x y).trans
    ((P.model h).chain_formula x y)

theorem word_eq (x y : (P.model h).Point) :
    Paper.word P.lattice P.axis (P.iso h x) (P.iso h y) =
      (P.model h).qword (QuotientGroup.mk x) (QuotientGroup.mk y) := by
  rw [Transport.word (P.iso h) (P.iso_lattice h) (P.iso_generator h)]
  exact ((P.model h).qword_formula x y).symm

variable (F : H ⧸ P.lattice → ℂ) {L : ℝ≥0}

def pull : (P.model h).Space → ℂ := F ∘ P.quotientIso h

lemma pull_mk (x : (P.model h).Point) :
    P.pull h F (QuotientGroup.mk x) = F (QuotientGroup.mk (P.iso h x)) := rfl

lemma pull_project (x : Vec d) :
    P.pull h F ((P.model h).project x) = F (QuotientGroup.mk (P.chart x)) := rfl

lemma pull_label (x : H) :
    P.pull h F ((P.model h).project (P.chart.symm x)) = F (QuotientGroup.mk x) := by
  rw [P.pull_project,P.chart.apply_symm_apply]

theorem pull_bound (hb : ∀ x, ‖F x‖ ≤ 1) : ∀ x, ‖P.pull h F x‖ ≤ 1 :=
  fun x => hb (P.quotientIso h x)

theorem pull_chain_iff :
    LipschitzWith L (P.pull h F) ↔
      ∀ x y : H, ‖F (QuotientGroup.mk x) - F (QuotientGroup.mk y)‖ ≤
        (L:ℝ) * Paper.chain P.lattice P.chart.symm x y := by
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro hl a b
    obtain ⟨x,rfl⟩ := (P.iso h).surjective a
    obtain ⟨y,rfl⟩ := (P.iso h).surjective b
    rw [P.chain_eq,← dist_eq_norm_sub]
    exact hl (QuotientGroup.mk x) (QuotientGroup.mk y)
  intro hl a b
  obtain ⟨x,rfl⟩ := (P.model h).project_surjective a
  obtain ⟨y,rfl⟩ := (P.model h).project_surjective b
  have ht := hl (P.iso h ((P.model h).ofVec x)) (P.iso h ((P.model h).ofVec y))
  rw [P.chain_eq,← dist_eq_norm_sub] at ht
  exact ht

theorem pull_word_iff :
    (P.model h).WordLipschitz L (P.pull h F) ↔
      ∀ x y : H, ‖F (QuotientGroup.mk x) - F (QuotientGroup.mk y)‖ ≤
        (L:ℝ) * Paper.word P.lattice P.axis x y := by
  let _ := (P.model h).wordMetric
  change LipschitzWith L (P.pull h F) ↔ _
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro hl a b
    obtain ⟨x,rfl⟩ := (P.iso h).surjective a
    obtain ⟨y,rfl⟩ := (P.iso h).surjective b
    rw [P.word_eq,← dist_eq_norm_sub]
    exact hl (QuotientGroup.mk x) (QuotientGroup.mk y)
  intro hl a b
  obtain ⟨x,rfl⟩ := (P.model h).project_surjective a
  obtain ⟨y,rfl⟩ := (P.model h).project_surjective b
  have ht := hl (P.iso h ((P.model h).ofVec x)) (P.iso h ((P.model h).ofVec y))
  rw [P.word_eq,← dist_eq_norm_sub] at ht
  exact ht

theorem pull_lip_iff :
    (LipschitzWith L (P.pull h F) ∨ (P.model h).WordLipschitz L (P.pull h F)) ↔
      P.PullLip L F :=
  or_congr (P.pull_chain_iff h F) (P.pull_word_iff h F)

theorem pull_lip (hl : P.PullLip L F) :
    LipschitzWith L (P.pull h F) ∨ (P.model h).WordLipschitz L (P.pull h F) :=
  (P.pull_lip_iff h F).mpr hl

#print axioms quotientIso
#print axioms chain_eq
#print axioms word_eq
#print axioms pull_project
#print axioms pull_label
#print axioms pull_bound
#print axioms pull_lip_iff
#print axioms pull_lip
end Cyclic.Orders.Nil.Malcev.Frame
end
