import OrdersBracketSubadd

/-! Equivalence of the simultaneous decomposition certificate with
the sum of the least rational tensor ranks, one for each arity. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

namespace Tensor
variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

def RankLE (G : Model d) (L : VecQ d →ₗ[ℚ] X) (r B : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → Factors d) (v : ι → X),
    Fintype.card ι ≤ B ∧ ∀ xs : List (VecQ d), xs.length = r →
      L (G.rightWord xs) = ∑ i, eval (u i) xs • v i

theorem RankLE.post {L : VecQ d →ₗ[ℚ] X} (h : RankLE G L s B) (P : X →ₗ[ℚ] Y) :
    RankLE G (P.comp L) s B := by
  obtain ⟨ι,ii,u,v,hi,he⟩ := h
  refine ⟨ι,ii,u,fun i => P (v i),hi,fun xs hx => ?_⟩
  rw [LinearMap.comp_apply,he xs hx,map_sum]
  simp only [map_smul]

theorem exists_rank_id (G : Model d) (r : ℕ) :
    ∃ n, RankLE G (LinearMap.id : VecQ d →ₗ[ℚ] VecQ d) r n := by
  have hb (x : VecQ d) : (∑ i, x i • (Pi.single i 1 : VecQ d)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  induction r with
  | zero =>
    refine ⟨0,Empty,inferInstance,isEmptyElim,isEmptyElim,by simp,fun xs hx => ?_⟩
    simp [List.length_eq_zero_iff.mp hx,rightWord]
  | succ r ih =>
    obtain ⟨n,ι,ii,u,v,_,he⟩ := ih
    cases r with
    | zero =>
      refine ⟨d,Fin d,inferInstance,fun i _ => LinearMap.proj i,fun i => Pi.single i 1,
        (Fintype.card_fin d).le,fun xs hx => ?_⟩
      match xs with
      | [] | _ :: _ :: _ => simp at hx
      | [x] => simpa only [LinearMap.id_apply,rightWord_singleton,eval_cons,eval_nil,
          LinearMap.proj_apply,mul_one] using (hb x).symm
    | succ r =>
      refine ⟨Fintype.card (Fin d × ι),Fin d × ι,inferInstance,
        fun i => prepend (LinearMap.proj i.1) (u i.2),
        fun i => G.bracketQ (Pi.single i.1 1) (v i.2),le_rfl,fun xs hx => ?_⟩
      cases xs with
      | nil => simp at hx
      | cons x xs =>
        have hs : xs.length = r + 1 := Nat.succ.inj hx
        have hn : xs ≠ [] := by rintro rfl; simp at hs
        have ht : G.rightWord xs = _ := he xs hs
        rw [LinearMap.id_apply,rightWord_cons _ _ hn,ht,Fintype.sum_prod_type]
        conv_lhs => rw [← hb x]
        simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
          Finset.smul_sum,eval_cons,smul_smul]
        rw [Finset.sum_comm]
        refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
        rw [mul_comm]
        rfl

theorem exists_rank (G : Model d) (L : VecQ d →ₗ[ℚ] X) (r : ℕ) :
    ∃ n, RankLE G L r n := by
  obtain ⟨n,h⟩ := exists_rank_id G r
  exact ⟨n,h.post L⟩

def arityRank (G : Model d) (L : VecQ d →ₗ[ℚ] X) (r : ℕ) :=
  Nat.find (exists_rank G L r)

theorem arityRank_spec (G : Model d) (L : VecQ d →ₗ[ℚ] X) (r : ℕ) :
    RankLE G L r (arityRank G L r) := Nat.find_spec _

theorem RankLE.bound {L : VecQ d →ₗ[ℚ] X} (h : RankLE G L s B) :
    arityRank G L s ≤ B := Nat.find_min' (exists_rank G L s) h

theorem arityRank_one (G : Model d) (W : Submodule ℚ (VecQ d)) :
    arityRank G W.mkQ 1 = finrank ℚ (VecQ d ⧸ W) := by
  apply le_antisymm
  · apply RankLE.bound
    let b := finBasis ℚ (VecQ d ⧸ W)
    refine ⟨Fin (finrank ℚ (VecQ d ⧸ W)),inferInstance,fun i _ => (b.coord i).comp W.mkQ,
      b,(Fintype.card_fin _).le,fun xs hx => ?_⟩
    match xs with
    | [] | _ :: _ :: _ => simp at hx
    | [x] =>
      simp only [rightWord_singleton,eval_cons,eval_nil,mul_one,LinearMap.comp_apply]
      exact (b.sum_repr _).symm
  obtain ⟨ι,ii,u,v,hi,he⟩ := arityRank_spec G W.mkQ 1
  let f : VecQ d →ₗ[ℚ] ι → ℚ := LinearMap.pi (fun i => u i 0)
  have hk : f.ker ≤ W := by
    intro x hx
    have h : W.mkQ x = 0 := by
      rw [← rightWord_singleton G x,he _ rfl]
      refine sum_eq_zero (fun i _ => ?_)
      have h0 : u i 0 x = 0 := congrFun (LinearMap.mem_ker.mp hx) i
      rw [eval_cons,h0]; simp
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  have hs : finrank ℚ (VecQ d ⧸ f.ker) ≤ Fintype.card ι := by
    rw [f.quotKerEquivRange.finrank_eq]
    exact f.range.finrank_le.trans (finrank_pi ℚ).le
  have := f.ker.finrank_quotient_add_finrank
  have := W.finrank_quotient_add_finrank
  have := Submodule.finrank_mono hk
  omega

theorem nilpotent (G : Model d) {xs : List (VecQ d)} (h : G.step < xs.length) :
    G.rightWord xs = 0 := by
  have hh : ∀ ys : List (VecQ d), G.rightWord ys ∈ G.layerQ ys.length := by
    intro ys
    induction ys with
    | nil => simp [rightWord]
    | cons y ys ih =>
      by_cases hy : ys = []
      · simp [hy]
      rw [rightWord_cons _ _ hy,List.length_cons,Nat.add_comm]
      exact G.bracketQ_layer (by simp) ih
  have ht := G.layerQ_antitone h (hh xs)
  rwa [layerQ_end,Submodule.mem_bot] at ht

theorem sum_rank_iff (G : Model d) (L : VecQ d →ₗ[ℚ] X) (s B : ℕ) :
    Cost s (fun xs => L (G.rightWord xs)) B ↔
      (∑ r ∈ Icc s G.step, arityRank G L r) ≤ B := by
  constructor
  · rintro ⟨ι,ii,r,u,v,hi,he⟩
    have hm (m : ℕ) (hm : m ∈ Icc s G.step) :
        arityRank G L m ≤ ∑ i : ι, if r i = m then 1 else 0 := by
      apply RankLE.bound
      refine ⟨{i // r i = m},inferInstance,fun i => u i.val,fun i => v i.val,?_,fun xs hx => ?_⟩
      · rw [Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
      · dsimp only at he
        rw [he xs (hx.symm ▸ (mem_Icc.mp hm).1)]
        rw [← Finset.sum_subtype (univ.filter (fun i => r i = m))
          (by simp) (fun i => eval (u i) xs • v i),Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi' : r i = m
        · simp [coeff,hx,hi']
        simp [coeff,hx,hi',Ne.symm hi']
    refine (Finset.sum_le_sum hm).trans ?_
    rw [Finset.sum_comm]
    apply le_trans _ hi
    conv_rhs => rw [← Finset.card_univ,Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_ite_eq]
    split <;> omega
  intro ht
  have hh : ∀ r : ℕ, RankLE G L r (arityRank G L r) := fun r => arityRank_spec _ _ r
  unfold RankLE at hh
  choose ι ii u v hι he using hh
  let S := Icc s G.step
  refine ⟨Σ r : S, ι r.val,inferInstance,fun i => i.1.val,fun i => u i.1.val i.2,
    fun i => v i.1.val i.2,?_,fun xs hx => ?_⟩
  · rw [Fintype.card_sigma]
    rw [Finset.sum_subtype S (p := fun r => r ∈ S) (fun _ => Iff.rfl)] at ht
    exact (Finset.sum_le_sum (fun i _ => hι i.val)).trans ht
  rw [Fintype.sum_sigma]
  by_cases hy : xs.length ≤ G.step
  · let m : S := ⟨xs.length,Finset.mem_Icc.mpr ⟨hx,hy⟩⟩
    rw [Finset.sum_eq_single m]
    · simp only [coeff,show m.val = xs.length from rfl,↓reduceIte]
      exact he xs.length xs rfl
    · intro r _ hr
      have hn : xs.length ≠ r.val := fun h => hr (Subtype.ext h.symm)
      simp [coeff,hn]
    · simp
  · have hz := nilpotent G (lt_of_not_ge hy)
    change L (G.rightWord xs) = _
    rw [hz,map_zero]
    symm
    apply sum_eq_zero
    intro r _
    have hn : xs.length ≠ r.val :=
      ne_of_gt ((mem_Icc.mp r.property).2.trans_lt (lt_of_not_ge hy))
    simp [coeff,hn]

theorem arityRank_pre {L : VecQ d →ₗ[ℚ] X} {M : VecQ e →ₗ[ℚ] X}
    (f : VecQ d →ₗ[ℚ] VecQ e) (r : ℕ)
    (he : ∀ xs : List (VecQ d), xs.length = r →
      L (G.rightWord xs) = M (H.rightWord (xs.map f))) :
    arityRank G L r ≤ arityRank H M r := by
  obtain ⟨ι,ii,u,v,hi,hm⟩ := arityRank_spec H M r
  apply RankLE.bound
  refine ⟨ι,ii,fun i j => (u i j).comp f,v,hi,fun xs hx => ?_⟩
  rw [he xs hx,hm _ (by simpa using hx)]
  simp only [eval_map]

theorem arityRank_pull (f : VecQ d →ₗ[ℚ] VecQ e)
    (hf : ∀ x y, f (G.bracketQ x y) = H.bracketQ (f x) (f y))
    (M : VecQ e →ₗ[ℚ] X) (r : ℕ) :
    arityRank G (M.comp f) r ≤ arityRank H M r :=
  arityRank_pre f r (fun xs _ => by rw [rightWord_map f hf]; rfl)

theorem arityRank_descend {L : VecQ d →ₗ[ℚ] X} {M : VecQ e →ₗ[ℚ] X}
    (f : VecQ d →ₗ[ℚ] VecQ e)
    (hf : ∀ x y, f (G.bracketQ x y) = H.bracketQ (f x) (f y))
    (hs : Function.Surjective f) (r : ℕ)
    (he : ∀ xs : List (VecQ d), xs.length = r →
      L (G.rightWord xs) = M (f (G.rightWord xs))) :
    arityRank H M r ≤ arityRank G L r := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  apply arityRank_pre g
  intro xs hx
  have heq : (⇑f ∘ ⇑g) = id := congrArg DFunLike.coe hg
  rw [he _ (by simpa using hx),← rightWord_map f hf,List.map_map,heq,List.map_id]

theorem arityRank_bot (G : Model d) (r : ℕ) :
    arityRank G (⊥ : Submodule ℚ (VecQ d)).mkQ r =
    arityRank G (LinearMap.id : VecQ d →ₗ[ℚ] VecQ d) r := by
  let p : Submodule ℚ (VecQ d) := ⊥
  let I : VecQ d →ₗ[ℚ] VecQ d := LinearMap.id
  exact le_antisymm ((arityRank_spec G I r).post p.mkQ).bound
    ((arityRank_spec G p.mkQ r).post (p.liftQ I bot_le)).bound

#print axioms arityRank_spec
#print axioms arityRank_one
#print axioms sum_rank_iff
#print axioms arityRank_pull
#print axioms arityRank_descend
#print axioms arityRank_bot
end Tensor
open Tensor

def jointRank (G : Model d) :=
  ∑ r ∈ Icc 1 G.step, arityRank G (LinearMap.id : VecQ d →ₗ[ℚ] VecQ d) r

theorem jointCost_iff (G : Model d) (B : ℕ) : G.JointCost ⊥ B ↔ G.jointRank ≤ B := by
  rw [JointCost,sum_rank_iff]
  simp only [jointRank,arityRank_bot]

theorem scalarCost_iff (G : Model d) (b : VecQ d →ₗ[ℚ] ℚ) (B : ℕ) :
    G.ScalarCost b B ↔ (∑ r ∈ Icc 2 G.step, arityRank G b r) ≤ B :=
  sum_rank_iff _ _ _ _

theorem jointRank_product {ι : Type} [Fintype ι] {m : ι → ℕ} (J : ∀ i, Model (m i)) :
    (Interleaved.model J).jointRank ≤ ∑ i, (J i).jointRank :=
  (jointCost_iff _ _).mp (jointCost_product J _ (fun _ =>
    (jointCost_iff _ _).mpr le_rfl))

#print axioms jointCost_iff
#print axioms scalarCost_iff
#print axioms jointRank_product
end Cyclic.Orders.Nil.Model
end
