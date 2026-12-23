import OrdersPromoteUpperDefs
import OrdersPromoteSymmetry

/-! Lift any relabelling of the retained steps while transferring
the fixed directions of the reference face to the prescribed face. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Upper
open Finset Moments Cube
open scoped Classical
set_option autoImplicit false
variable {k j D E : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]
  {η ε : ℝ} {B : Balls V} {a : Word k → Params k H → V}

def complement (u : Word k) (hu : u.card = j) : Fin (k-j) ≃ {i // i ∉ u} :=
  Equiv.ofBijective (fun i => (⟨free u hu i,free_notMem u hu i⟩ : {i // i ∉ u})) (by
    refine ⟨fun i l he => (free u hu).injective (congrArg (fun a : {i // i ∉ u} => a.val) he),?_⟩
    rintro ⟨i,hi⟩
    have he : i ∈ univ.map (free u hu) := by rw [free_map]; exact mem_compl.mpr hi
    obtain ⟨l,_,hl⟩ := mem_map.mp he
    exact ⟨l,Subtype.ext hl⟩)

lemma lift_perm (u : Word k) (hu : u.card = j) (v : Word k) (hv : v.card = j)
    (τ : Equiv.Perm (Fin (k-j))) :
    ∃ σ : Equiv.Perm (Fin k), u.map σ.toEmbedding = v ∧
      ∀ i, σ (free u hu i) = free v hv (τ i) := by
  let A : {i // i ∈ u} ≃ {i // i ∈ v} :=
    (u.equivFinOfCardEq hu).trans (v.equivFinOfCardEq hv).symm
  let F := (complement u hu).symm.trans (τ.trans (complement v hv))
  let σ := Equiv.subtypeCongr (p := fun i => i ∈ u) (q := fun i => i ∈ v) A F
  refine ⟨σ,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      change σ y ∈ v
      simp only [σ,Equiv.subtypeCongr,Equiv.trans_apply,
        Equiv.sumCompl_symm_apply_of_pos hy,Equiv.sumCongr_apply,Sum.map_inl,
        Equiv.sumCompl_apply_inl]
      exact (A ⟨y,hy⟩).property
    rw [card_map,hu,hv]
  intro i
  have he : σ (free u hu i) = (F (complement u hu i)).val := by
    simp only [σ,Equiv.subtypeCongr,Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_neg (free_notMem u hu i),Equiv.sumCongr_apply,
      Sum.map_inr,Equiv.sumCompl_apply_inr]
    rfl
  rw [he]
  simp only [F,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

lemma lifted_proj (u : Word k) (hu : u.card = j) (v : Word k) (hv : v.card = j)
    (τ : Equiv.Perm (Fin (k-j))) (σ : Equiv.Perm (Fin k)) (hσ : u.map σ.toEmbedding = v)
    (hf : ∀ i, σ (free u hu i) = free v hv (τ i)) (c : Params k H) :
    upperProj u hu (Repair.permute σ c) = Repair.permute τ (upperProj v hv c) := by
  apply Prod.ext
  · funext i
    change c.1 (σ (free u hu i)) = c.1 (free v hv (τ i))
    rw [hf]
  change c.2 + ∑ i ∈ u, c.1 (σ i) = c.2 + ∑ i ∈ v, c.1 i
  rw [← hσ,sum_map]
  rfl

variable [Fintype H]

lemma transport (ha : MetricLaws B D a j η) (u : Word k) (hu : u.card = j)
    {R : Params (k-j) H → V}
    (hr : pr (fun c => ¬B.near E (a u c - R (upperProj u hu c))) ≤ ε)
    (v : Word k) (hv : v.card = j) (τ : Equiv.Perm (Fin (k-j))) :
    pr (fun c => ¬B.near (D+E)
      (a v c - R (Repair.permute τ (upperProj v hv c)))) ≤ η+ε := by
  obtain ⟨σ,hσ,hf⟩ := lift_perm u hu v hv τ
  have ht := (pr_iso (Repair.permute σ) (fun c =>
    ¬B.near E (a u c - R (upperProj u hu c)))).le.trans hr
  refine combine (ha.perm σ) ht ?_
  intro c he h
  rw [not_not] at he h ⊢
  have h₁ := he u hu.le
  rw [hσ] at h₁
  rw [lifted_proj u hu v hv τ σ hσ hf] at h
  exact B.join (B.symm h₁) h

lemma order_bound (ha : MetricLaws B D a j η) (u : Word k) (hu : u.card = j)
    {R : Params (k-j) H → V}
    (hr : pr (fun c => ¬B.near E (a u c - R (upperProj u hu c))) ≤ ε)
    (τ : Equiv.Perm (Fin (k-j))) :
    pr (fun c => ¬B.near (D+E+E) (R (Repair.permute τ c) - R c)) ≤ η+ε+ε := by
  rw [← pr_upperProj u hu]
  refine combine (transport ha u hu hr u hu τ) hr ?_
  intro c hp hq
  exact not_not.mpr (B.join (B.symm (not_not.mp hp)) (not_not.mp hq))

#print axioms order_bound
end Cyclic.Orders.Agreement.Upper
end
