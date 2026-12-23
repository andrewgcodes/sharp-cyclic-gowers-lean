import OrdersQuotDefs
import Mathlib.Data.Finset.Sort

/-! Select a rational quotient basis from the last coordinate to the
first. Every terminal segment still spans its image. In particular,
projection to the chosen axes is triangular for any sorted weights. -/

noncomputable section
namespace Cyclic.Orders.Nil
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e : ℕ}

namespace TailBasis
variable {E : Type} [AddCommGroup E] [Module ℚ E]
variable (v : Fin d → E)

def good : Finset (Fin d) :=
  univ.filter fun i => v i ∉ Submodule.span ℚ (v '' Set.Ioi i)

lemma test (i : Fin d) :
    i ∈ good v ↔ v i ∉ Submodule.span ℚ (v '' Set.Ioi i) := by simp [good]

lemma indep (f : Fin e → Fin d) (hf : StrictMono f) (hg : ∀ i, f i ∈ good v) :
    LinearIndependent ℚ (fun i => v (f i)) := by
  induction e with
  | zero => exact linearIndependent_empty_type
  | succ e ih =>
    apply linearIndependent_finSucc.mpr
    refine ⟨ih (fun i => f i.succ) (fun _ _ h => hf (Fin.succ_lt_succ_iff.mpr h))
      (fun i => hg i.succ),?_⟩
    intro h
    apply (test v _).mp (hg 0)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨i,rfl⟩
    exact ⟨f i.succ,hf (Fin.succ_pos i),rfl⟩

lemma propagate (P : Fin d → Prop) (hp : ∀ i j, i < j → P i → P j)
    (T : Submodule ℚ E) (hT : ∀ i ∈ good v, P i → v i ∈ T) :
    ∀ i, P i → v i ∈ T := by
  intro i hi
  by_contra hn
  let S := univ.filter (fun j => P j ∧ v j ∉ T)
  have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hn⟩⟩
  let j := S.max' hs
  obtain ⟨hj,hv⟩ := (mem_filter.mp (S.max'_mem hs)).2
  have hx : Submodule.span ℚ (v '' Set.Ioi j) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    by_contra h
    exact (not_le_of_gt hk) (S.le_max' k (mem_filter.mpr ⟨mem_univ _,hp j k hk hj,h⟩))
  exact hv (hT j ((test v j).mpr (fun h => hv (hx h))) hj)

theorem select (h : Submodule.span ℚ (Set.range v) = ⊤) :
    ∃ (e : ℕ) (ι : Fin e ↪o Fin d) (b : Basis (Fin e) ℚ E),
      (∀ j, b j = v (ι j)) ∧ ∀ j i, ι j < i → b.equivFun (v i) j = 0 := by
  let S := good v
  let f := S.orderEmbOfFin rfl
  have hf : LinearIndependent ℚ (fun j => v (f j)) :=
    indep v f f.strictMono (S.orderEmbOfFin_mem _)
  have he (i : Fin d) (hi : i ∈ good v) : ∃ j, f j = i := by
    change i ∈ Set.range f
    rw [show Set.range f = (S : Set (Fin d)) from S.range_orderEmbOfFin _]
    exact hi
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range fun j => v (f j)) := by
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply propagate v (fun _ => True) (by simp) _ _ i trivial
    intro l hl _
    obtain ⟨j,rfl⟩ := he l hl
    exact Submodule.subset_span ⟨j,rfl⟩
  let b := Basis.mk hf hspan
  have hb (j) : b j = v (f j) := Basis.mk_apply _ _ _
  refine ⟨S.card,f,b,hb,fun j => ?_⟩
  let T := (b.coord j).ker
  have hh : ∀ i ∈ good v, f j < i → v i ∈ T := by
    intro i hi hj
    obtain ⟨l,rfl⟩ := he i hi
    change b.equivFun (v (f l)) j = 0
    rw [← hb,Basis.equivFun_self,if_neg (by rintro rfl; exact lt_irrefl _ hj)]
  exact propagate v (fun i => f j < i) (fun _ _ hi hj => lt_trans hj hi) T hh

end TailBasis

structure QuotBasis (W : Submodule ℚ (VecQ d)) (e : ℕ) where
  key : Fin e ↪o Fin d
  projQ : VecQ d →ₗ[ℚ] VecQ e
  ker : projQ.ker = W
  pivot : ∀ j, projQ (Pi.single (key j) 1) = Pi.single j 1
  tri : ∀ j i, key j < i → projQ (Pi.single i 1) j = 0

theorem quotient_basis (W : Submodule ℚ (VecQ d)) :
    ∃ e : ℕ, e = finrank ℚ (VecQ d ⧸ W) ∧ Nonempty (QuotBasis W e) := by
  let v := fun i => W.mkQ (Pi.single i 1)
  have hv : Submodule.span ℚ (Set.range v) = ⊤ := by
    have h := congrArg (Submodule.map W.mkQ) (Pi.basisFun ℚ (Fin d)).span_eq
    rw [Submodule.map_span,Submodule.map_top,LinearMap.range_eq_top.mpr W.mkQ_surjective,
      ← Set.range_comp] at h
    simpa only [v,Function.comp_def,Pi.basisFun_apply] using h
  obtain ⟨n,f,b,hb,ht⟩ := TailBasis.select v hv
  let P := b.equivFun.toLinearMap.comp W.mkQ
  refine ⟨n,(finrank_eq_card_basis b).trans (Fintype.card_fin _) |>.symm,
    ⟨⟨f,P,?_,?_,ht⟩⟩⟩
  · rw [show P = b.equivFun.toLinearMap.comp W.mkQ from rfl,LinearMap.ker_comp,
      LinearEquiv.ker,Submodule.comap_bot,Submodule.ker_mkQ]
  · intro j
    funext l
    change b.equivFun (v (f j)) l = _
    rw [← hb,b.equivFun_self]
    simp [Pi.single_apply,eq_comm]

#print axioms quotient_basis
end Cyclic.Orders.Nil
end
