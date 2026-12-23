import OrdersReturnFit
import OrdersReturnBase
import OrdersReturnCube

/-! From ordinary ordered rank and extension to exact sparse rank.
The only finite-dimensional argument is performed on the span of the fit. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Module Ordered

lemma rank_zero : Rank 0 := by
  refine ⟨1,le_rfl,?_⟩
  intro n hn H V _ _ _ _ P F hp _
  let W := Submodule.span ℚ ({F Fin.elim0} : Set V)
  refine ⟨W,inferInstance,?_,?_⟩
  · exact (finrank_span_le_card (R := ℚ) ({F Fin.elim0} : Set V)).trans (by simp)
  rw [one_mul]
  apply hp.trans (pr_mono ?_)
  intro x hx
  refine ⟨hx,Submodule.subset_span ?_⟩
  exact Set.mem_singleton_iff.mpr (congrArg F (Subsingleton.elim _ _))

lemma ordinary_span {K : ℕ} (h : Ordinary s K) (hn : 2 ≤ n)
    {G : Row s H V} (hG : A s n G) :
    ∃ (W : Submodule ℚ V) (g : Row s H V), Module.Finite ℚ W ∧ finrank ℚ W ≤ K*n^s ∧
      D s (K*n) g ∧ ∀ x, G x - g x ∈ W := by
  let U := Submodule.span ℚ (Set.range G)
  have : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  obtain ⟨Y,hY⟩ := U.exists_isCompl
  let P := U.projectionOnto Y hY
  obtain ⟨L,hL,he⟩ := h hn _ (hG.map P)
  let W := (LinearMap.range (LinearMap.id-L)).map U.subtype
  refine ⟨W,_,inferInstance,(Submodule.finrank_map_le _ _).trans hL,he.map U.subtype,?_⟩
  intro x
  refine ⟨P (G x)-L (P (G x)),⟨P (G x),rfl⟩,?_⟩
  rw [map_sub,show U.subtype (P (G x)) = G x from
    Submodule.projection_apply_of_mem_left hY (Submodule.subset_span ⟨x,rfl⟩)]

theorem rank_step {K : ℕ} (hk : 1 ≤ K) (h : Ordinary (s+1) K)
    (fit : Fits (s+1)) (ih : Rank s) : Rank (s+1) := by
  obtain ⟨b,hb,hf⟩ := fit
  obtain ⟨c,_,hc⟩ := remove ih
  let C := K*b^(s+1) + c*(K*b)^s + c*(K*b)
  have hpos : 0 < K*b^(s+1) := Nat.mul_pos hk (pow_pos hb _)
  refine ⟨C,by unfold C; omega,?_⟩
  intro n hn H V _ _ _ _ P F hd hl
  have hn' : n ≤ b*n := Nat.le_mul_of_pos_left n hb
  have hn'' : b*n ≤ K*(b*n) := Nat.le_mul_of_pos_left _ hk
  obtain ⟨G,hG,hp⟩ := hf hn P F hd hl
  obtain ⟨W,g,hW,hw,he,ha⟩ := ordinary_span h (hn.trans hn') hG
  obtain ⟨Y,hY,hy,hp'⟩ := hc ((hn.trans hn').trans hn'') (fun x => P x ∧ G x = F x)
    F g W ((eps_le hn'').trans hp)
    (hl.restrict (hn'.trans hn'') (fun _ hP => hP.1)) he
    (fun x hx => by rw [← hx.2]; exact ha x)
  refine ⟨Y,hY,hy.trans ((Nat.add_le_add_right hw _).trans ?_),?_⟩
  · rw [mul_pow,← mul_assoc,← mul_assoc K b,mul_pow,← mul_assoc]
    exact (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega : 0 < n) (Nat.le_succ s)))).trans
        (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · refine (eps_le (show c*(K*(b*n)) ≤ C*n by
      rw [← mul_assoc K,← mul_assoc]
      exact Nat.mul_le_mul_right n (Nat.le_add_left _ _))).trans
        (hp'.trans (pr_mono fun _ hx => ⟨hx.1.1,hx.2⟩))

lemma ranks (he : ∀ s, ∃ e, Extension s e)
    (hb : ∀ m, ∃ K : ℕ, 1 ≤ K ∧ Drop.Lower m 0 K) (s : ℕ) : Rank s := by
  have fit (r : ℕ) : Fits r := by
    induction r with
    | zero => exact fit_zero
    | succ r ih =>
      obtain ⟨_,h⟩ := he r
      exact fit_step h ih
  induction s with
  | zero => exact rank_zero
  | succ s ih =>
    obtain ⟨K,hK,h⟩ := hb s
    exact rank_step hK (ordinary h) (fit _) ih

theorem separate_rank (h : Rank s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ {H V : Type} [AddCommGroup H]
      [Fintype H] [AddCommGroup V] [Module ℚ V] (P : Steps s H → Prop)
      (F : Steps s H → V), eps n ≤ pr P → Separate P F →
      ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧ finrank ℚ W ≤ C*n^s ∧
        eps (C*n) ≤ pr (fun x => P x ∧ F x ∈ W) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro n hn H V _ _ _ _ P F hd hf
  exact h hn P F hd (hf.lines _)

#print axioms ranks
#print axioms separate_rank
end Cyclic.Orders.Return
end
