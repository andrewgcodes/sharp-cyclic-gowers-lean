import OrdersOrderedAtom
import OrdersReturnTag
import LinkRankMixed
import CoordRankPFR

/-! Regular functions have logarithmic rank modulo small range. Encode
the graph in a finite integral lattice and use integer weak PFR. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Module Ordered RankGraph Counting
open scoped Pointwise

omit [AddCommGroup H] in
lemma integerize (f : H → V) :
    ∃ (d : ℕ) (w : H → Fin d → ℤ) (L : (Fin d → ℚ) →ₗ[ℚ] V),
      (∀ x, L (Short.rat (w x)) = f x) ∧
      ∀ x y u v, f x-f y = f u-f v → w x-w y = w u-w v := by
  let U := Submodule.span ℤ (Set.range f)
  let : Module.Finite ℤ U := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  have : IsAddTorsionFree V := .of_module_rat _
  let b := Module.finBasis ℤ U
  let y : H → U := fun x => ⟨f x,Submodule.subset_span ⟨x,rfl⟩⟩
  refine ⟨finrank ℤ U,fun x => b.equivFun (y x),
    Fintype.linearCombination ℚ (fun i => (b i).val),?_,?_⟩
  · intro x
    have hh := congrArg U.subtype (b.sum_repr (y x))
    simp only [map_sum,map_smul,Submodule.subtype_apply] at hh
    simpa only [Fintype.linearCombination_apply,Short.rat,Basis.equivFun_apply,
      Int.cast_smul_eq_zsmul] using hh
  · intro x y' u v he
    rw [← map_sub,← map_sub]
    exact congrArg b.equivFun (Subtype.ext he)

lemma popular_rank (hn : 2 ≤ n) {f : H → V} (hf : Regular n f) :
    ∃ W : Submodule ℚ V, Module.Finite ℚ W ∧ finrank ℚ W ≤ 121*n ∧
      eps (121*n) ≤ pr (fun x => f x ∈ W) := by
  obtain ⟨d,w,L,hw,he⟩ := integerize f
  obtain ⟨P,hP⟩ := hf
  choose i hi using hP
  let code := fun a : H × H => (a.1-a.2,i (a.1-a.2) a.2)
  let A := graph (fun _ => True) w
  have hsize : len A = size H := by rw [graph_len]; simp [num,size]
  have hne : A.Nonempty := card_pos.mp (Nat.cast_pos.mp (hsize.symm ▸ size_pos H))
  have hm : len (A-A) ≤ ((2:ℝ)^n)^1 * len A := by
    have hb : len (A-A) ≤ size (H × Ordered.Idx n) := by
      apply graph_bound (fun _ => True) w code
      intro x y u v _ _ _ _ h
      change (x-y,i (x-y) y) = (u-v,i (u-v) v) at h
      obtain ⟨hxy,hi'⟩ := Prod.mk.inj h
      refine Prod.ext hxy (he _ _ _ _ ?_)
      have ha := hi (x-y) y
      have hb := hi (u-v) v
      rw [sub_add_cancel,hi',hxy] at ha
      rw [sub_add_cancel] at hb
      have eq := ha.trans hb.symm
      exact neg_injective ((show -(f x-f y) = -(f u-f v) by
        rw [neg_sub,neg_sub]
        apply add_left_cancel (a := f (u-v))
        simpa only [← add_sub_assoc] using eq))
    rw [size_prod,idx_size'] at hb
    rw [hsize,pow_one,mul_comm]
    exact hb
  obtain ⟨T,hT,ht,hr⟩ := Coord.Rank.thin Coord.Rank.weakPFR 1 A hne
    (show 1 ≤ n by omega) (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n ≠ 0)) le_rfl hm
  let U := Submodule.span ℚ (Set.range (fun x : ↥T => Short.rat x.val.2))
  refine ⟨U.map L,inferInstance,(Submodule.finrank_map_le _ _).trans hr,?_⟩
  rw [hsize,← pow_mul,Nat.mul_comm n] at ht
  rw [le_pr,eps,one_div,inv_mul_eq_div]
  apply ht.trans ((graph_restrict hT).trans (num_mono ?_))
  intro x hx
  exact ⟨Short.rat (w x),Submodule.subset_span ⟨(⟨(x,w x),hx⟩ : ↥T),rfl⟩,hw x⟩

def cost {V : Type} [AddCommGroup V] [Module ℚ V] (L : V →ₗ[ℚ] V) : ℕ :=
  finrank ℚ (LinearMap.range (LinearMap.id - L))

lemma quotient (W : Submodule ℚ V) :
    ∃ L : V →ₗ[ℚ] V, cost L = finrank ℚ W ∧ ∀ x ∈ W, L x = 0 := by
  obtain ⟨Y,hY⟩ := W.exists_isCompl
  refine ⟨LinearMap.id - W.projection Y hY,?_,fun x hx => ?_⟩
  · rw [cost,sub_sub_cancel,Submodule.range_projection hY]
  · rw [LinearMap.sub_apply,LinearMap.id_apply,
      Submodule.projection_apply_of_mem_left hY hx,sub_self]

lemma regular_rank (hn : 2 ≤ n) {f : H → V} (hf : Regular n f) :
    ∃ L : V →ₗ[ℚ] V, cost L ≤ 121*n ∧
      ∃ P : Ordered.Idx (1210*n) → V, ∀ x, ∃ i, L (f x) = P i := by
  obtain ⟨W,_,hw,hp⟩ := popular_rank hn hf
  obtain ⟨L,hl,hL⟩ := quotient W
  refine ⟨L,hl.le.trans hw,?_⟩
  have b : Bounds (fun (_ : ℕ) (x : V) => x = 0) :=
    ⟨fun _ => rfl,fun hx _ => hx,fun hx hy => by rw [hx,hy,add_zero],
      fun hx hy => by rw [hx,hy,sub_zero]⟩
  obtain ⟨P,hP⟩ := (hf.map L).mono (show n ≤ 121*n by omega)
  obtain ⟨Q,hQ⟩ := b.atom (by omega : 1 ≤ 121*n) (fun x => L (f x)) P
    (fun t u => by obtain ⟨i,hi⟩ := hP t u; exact ⟨i,sub_eq_zero.mpr hi⟩)
    (hp.trans (pr_mono (fun x => hL (f x))))
  rw [show 1210*n = 10*(121*n) by omega]
  exact ⟨Q,fun x => by obtain ⟨i,hi⟩ := hQ x; exact ⟨i,sub_eq_zero.mp hi⟩⟩

#print axioms regular_rank
end Cyclic.Orders.Return
end
