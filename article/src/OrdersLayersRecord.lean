import OrdersBracketCost
import OrdersPromoteDefs
import OrdersShortLie

/-! A family of scalar decompositions with a budget on the sum of
their costs. Cutting by a new covector drops dimension strictly,
so the number of new covectors is bounded by the previous layer. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e j B C R : ℕ} {G : Model d} {H : Model e} {U W : Submodule ℚ (VecQ d)}

def Recorded (G : Model d) (U : Submodule ℚ (VecQ d)) (R : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → VecQ d →ₗ[ℚ] ℚ) (c : ι → ℕ),
    (∑ i, c i) ≤ R ∧ (∀ i, G.ScalarCost (b i) (c i)) ∧
      ∀ x, x ∈ U ↔ x ∈ G.layerQ 2 ∧ ∀ i, b i x = 0

theorem recorded_second (G : Model d) (R : ℕ) : G.Recorded (G.layerQ 2) R := by
  exact ⟨Empty,inferInstance,0,0,by simp,fun i => i.elim,by simp⟩

namespace Recorded

theorem mono (h : G.Recorded U R) (hr : R ≤ C) : G.Recorded U C := by
  obtain ⟨ι,t,b,c,hc,hb,he⟩ := h
  exact ⟨ι,t,b,c,hc.trans hr,hb,he⟩

theorem cut (h : G.Recorded U R) {b : VecQ d →ₗ[ℚ] ℚ} (hb : G.ScalarCost b B) :
    G.Recorded (U ⊓ b.ker) (R+B) := by
  obtain ⟨ι,t,u,c,hc,hu,he⟩ := h
  refine ⟨ι ⊕ Unit,inferInstance,Sum.elim u (fun _ => b),Sum.elim c (fun _ => B),?_,?_,?_⟩
  · simpa [Fintype.sum_sum_type] using Nat.add_le_add_right hc B
  · rintro (i | i)
    · exact hu i
    · exact hb
  intro x
  simp only [Submodule.mem_inf,he,LinearMap.mem_ker,Sum.forall,Sum.elim_inl,Sum.elim_inr,
    forall_const,and_assoc]

theorem promote_aux {U : Submodule ℚ (VecQ d)} {R : ℕ} (h : G.Recorded U R) (hu : U ≤ G.layerQ (j-1))
    (hl : G.faceSpace j B ≤ U) :
    G.Recorded (G.faceSpace j B) (R+finrank ℚ U * B) := by
  by_cases he : U ≤ G.faceSpace j B
  · rw [← le_antisymm he hl]
    exact h.mono (Nat.le_add_right _ _)
  have hex : ∃ x ∈ U, x ∉ G.faceSpace j B := by
    by_contra! hh
    exact he (fun x hx => hh x hx)
  obtain ⟨x,hx,hn⟩ := hex
  rw [G.mem_faceSpace] at hn
  rw [and_iff_right (hu hx)] at hn
  push Not at hn
  obtain ⟨b,hb,hc,hn⟩ := hn
  have ht : U ⊓ b.ker < U :=
    lt_of_le_not_ge inf_le_left (fun hh => hn (hh hx).2)
  have hd := Submodule.finrank_lt_finrank_of_lt ht
  have he' : G.faceSpace j B ≤ U ⊓ b.ker :=
    le_inf hl (fun y hy => ((G.mem_faceSpace _ _ _).mp hy).2 b hb hc)
  have hh := (h.cut hc).promote_aux (inf_le_left.trans hu) he'
  refine hh.mono ?_
  rw [Nat.add_assoc,add_comm B,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right B hd) _
termination_by finrank ℚ U
decreasing_by exact hd

theorem promote (h : G.Recorded (G.layerQ (j-1)) R) (B : ℕ) :
    G.Recorded (G.faceSpace j B) (R+finrank ℚ (G.layerQ (j-1)) * B) :=
  h.promote_aux le_rfl (G.faceSpace_le _ _)

theorem descend (h : G.Recorded U R) (π : G.Hom H) (hc : Continuous π.toFun)
    (hs : Function.Surjective (π.logQ hc)) (hk : (π.logQ hc).ker ≤ U)
    (hv : (G.layerQ 2).map (π.logQ hc) = H.layerQ 2) :
    H.Recorded (U.map (π.logQ hc)) R := by
  obtain ⟨ι,t,b,c,hc',hb,he⟩ := h
  choose a ha using fun i =>
    Tensor.factor (π.logQ hc) (b i) (fun x hx => ((he x).mp (hk hx)).2 i)
  refine ⟨ι,t,a,c,hc',fun i => (hb i).descend _ (π.logQ_bracket hc) hs
    (fun _ _ => ha i _),?_⟩
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hy,hy'⟩ := (he y).mp hy
    rw [← hv]
    exact ⟨⟨y,hy,rfl⟩,fun i => (ha i _).trans (hy' i)⟩
  rw [← hv]
  rintro ⟨⟨y,hy,rfl⟩,ha'⟩
  exact ⟨y,(he y).mpr ⟨hy,fun i => (ha i _).symm.trans (ha' i)⟩,rfl⟩

lemma sum_codim {ι : Type} (V : ι → Submodule ℚ (VecQ d)) (s : Finset ι) :
    finrank ℚ (VecQ d ⧸ s.inf V) ≤ ∑ i ∈ s, finrank ℚ (VecQ d ⧸ V i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [inf_empty,sum_empty]
    have he := (⊤ : Submodule ℚ (VecQ d)).finrank_quotient_add_finrank
    rw [finrank_top] at he
    omega
  | @insert i s hi ih =>
    rw [inf_insert,sum_insert hi]
    exact (codim_inf_le _ _).trans (Nat.add_le_add_left ih _)

theorem radical (h : G.Recorded U R) :
    ∃ V : Submodule ℚ (VecQ d), finrank ℚ (VecQ d ⧸ V) ≤ R ∧
      ∀ x ∈ V, ∀ y, G.bracketQ x y ∈ U := by
  obtain ⟨ι,t,b,c,hc,hb,he⟩ := h
  choose V hv hV using fun i => (hb i).radical
  refine ⟨univ.inf V,(sum_codim _ _).trans ((sum_le_sum (fun i _ => hv i)).trans hc),?_⟩
  intro x hx y
  have ha : x ∈ G.layerQ 1 := by simp
  have hy : y ∈ G.layerQ 1 := by simp
  exact (he _).mpr ⟨G.bracketQ_layer ha hy,fun i =>
    hV i x ((show univ.inf V ≤ V i from Finset.inf_le (mem_univ i)) hx) y⟩

#print axioms promote
#print axioms descend
#print axioms radical
end Recorded
end Cyclic.Orders.Nil.Model
end
