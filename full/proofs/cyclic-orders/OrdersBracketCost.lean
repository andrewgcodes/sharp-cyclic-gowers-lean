import OrdersBracketDefs

noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

namespace Tensor
variable {X Y Z : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    [AddCommGroup Z] [Module ℚ Z]
    {F : List (VecQ d) → X} {P : List (VecQ d) → Y}

theorem factor (f : X →ₗ[ℚ] Y) (g : X →ₗ[ℚ] Z) (hk : f.ker ≤ g.ker) :
    ∃ L : Y →ₗ[ℚ] Z, ∀ x, L (f x) = g x := by
  obtain ⟨L,hL⟩ := ((f.ker.liftQ g hk).comp f.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨L, fun x => ?_⟩
  have h := LinearMap.congr_fun hL (f.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    Submodule.liftQ_apply,Submodule.subtype_apply,LinearMap.quotKerEquivRange_apply_mk] using h

theorem Cost.mono (h : Cost s F B) (hB : B ≤ C) : Cost s F C := by
  obtain ⟨ι,ii,r,u,v,hi,he⟩ := h
  exact ⟨ι,ii,r,u,v,hi.trans hB,he⟩

theorem Cost.map (h : Cost s F B) (f : VecQ e →ₗ[ℚ] VecQ d) (L : X →ₗ[ℚ] Y)
    {Q : List (VecQ e) → Y} (ht : s ≤ t)
    (hL : ∀ xs : List (VecQ e), t ≤ xs.length → L (F (xs.map f)) = Q xs) :
    Cost t Q B := by
  obtain ⟨ι,ii,r,u,v,hi,he⟩ := h
  refine ⟨ι,ii,r,fun i j => (u i j).comp f,fun i => L (v i),hi,fun xs hx => ?_⟩
  rw [← hL xs hx,he _ (by simpa using ht.trans hx),map_sum]
  simp only [map_smul,coeff_map]

theorem Cost.post (h : Cost s F B) (L : X →ₗ[ℚ] Y) (ht : s ≤ t)
    (hL : ∀ xs : List (VecQ d), t ≤ xs.length → L (F xs) = P xs) :
    Cost t P B := by
  exact h.map LinearMap.id L ht (by simpa using hL)

theorem Cost.prod (h : Cost s F B) (h' : Cost s P C) :
    Cost s (fun xs => (F xs,P xs)) (B+C) := by
  obtain ⟨ι,ii,r,u,v,hi,he⟩ := h
  obtain ⟨κ,kk,a,l,w,hk,hf⟩ := h'
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim r a,Sum.elim u l,
    Sum.elim (fun i => (v i,0)) (fun j => (0,w j)),
    by rw [Fintype.card_sum]; exact Nat.add_le_add hi hk,fun xs hx => ?_⟩
  change (F xs,P xs) = _
  rw [Fintype.sum_sum_type,he _ hx,hf _ hx]
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum]

theorem Cost.radical (h : Cost s F B) :
    ∃ U : Submodule ℚ (VecQ d), finrank ℚ (VecQ d ⧸ U) ≤ B ∧
      ∀ x ∈ U, ∀ xs : List (VecQ d), s ≤ xs.length+1 → F (x :: xs) = 0 := by
  obtain ⟨ι,ii,r,u,v,hi,he⟩ := h
  let f : VecQ d →ₗ[ℚ] ι → ℚ := LinearMap.pi (fun i => u i 0)
  refine ⟨f.ker,?_,fun x hx xs hs => ?_⟩
  · rw [f.quotKerEquivRange.finrank_eq]
    exact f.range.finrank_le.trans ((finrank_pi ℚ).le.trans hi)
  rw [he (x :: xs) hs]
  apply Finset.sum_eq_zero
  intro i _
  have h0 : u i 0 x = 0 := congrFun (LinearMap.mem_ker.mp hx) i
  simp [coeff,eval_cons,h0]

end Tensor

open Tensor

theorem JointCost.mono (h : G.JointCost W B) (hB : B ≤ C) : G.JointCost W C :=
  Cost.mono h hB

theorem ScalarCost.mono (h : G.ScalarCost b B) (hB : B ≤ C) : G.ScalarCost b C :=
  Cost.mono h hB

theorem JointCost.scalar (h : G.JointCost W B) (hb : W ≤ LinearMap.ker b) :
    G.ScalarCost b B :=
  Cost.post h (W.liftQ b hb) (by decide : 1 ≤ 2) (by intros; rfl)

theorem ScalarCost.pull (h : G.ScalarCost b B) (f : VecQ e →ₗ[ℚ] VecQ d)
    (hf : ∀ x y, f (H.bracketQ x y) = G.bracketQ (f x) (f y)) :
    H.ScalarCost (b.comp f) B :=
  Cost.map h f LinearMap.id le_rfl (fun xs _ => by rw [rightWord_map f hf]; rfl)

theorem JointCost.pull (h : G.JointCost W B) (f : VecQ e →ₗ[ℚ] VecQ d)
    (hf : ∀ x y, f (H.bracketQ x y) = G.bracketQ (f x) (f y)) :
    H.JointCost (W.comap f) B := by
  obtain ⟨L,hL⟩ := factor (W.mkQ.comp f) (W.comap f).mkQ (by
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.ker_mkQ])
  exact Cost.map h f L le_rfl (fun xs _ => by rw [rightWord_map f hf]; exact hL _)

theorem JointCost.inf (h : G.JointCost W B) (hV : G.JointCost V C) :
    G.JointCost (W ⊓ V) (B+C) := by
  obtain ⟨L,hL⟩ := factor (W.mkQ.prod V.mkQ) (W ⊓ V).mkQ (by
    simp [LinearMap.ker_prod])
  exact (Cost.prod h hV).post L le_rfl (fun _ _ => hL _)

theorem ScalarCost.radical (h : G.ScalarCost b B) :
    ∃ U : Submodule ℚ (VecQ d), finrank ℚ (VecQ d ⧸ U) ≤ B ∧
      ∀ x ∈ U, ∀ y, b (G.bracketQ x y) = 0 := by
  obtain ⟨U,hU,he⟩ := Cost.radical h
  refine ⟨U,hU,fun x hx y => ?_⟩
  simpa [rightWord] using he x hx [y] le_rfl

theorem JointCost.finrank_le (h : G.JointCost W B) :
    finrank ℚ (VecQ d ⧸ W) ≤ B := by
  obtain ⟨U,hU,he⟩ := Cost.radical h
  have hu : U ≤ W := by
    intro x hx
    have h₀ : W.mkQ x = 0 := by simpa using he x hx [] le_rfl
    exact (Submodule.Quotient.mk_eq_zero W).mp h₀
  have := U.finrank_quotient_add_finrank
  have := W.finrank_quotient_add_finrank
  have := Submodule.finrank_mono hu
  omega

variable {T : Submodule ℚ (VecQ e)} {b₂ : VecQ e →ₗ[ℚ] ℚ}

theorem ScalarCost.descend (h : G.ScalarCost b B) (f : VecQ d →ₗ[ℚ] VecQ e)
    (hf : ∀ x y, f (G.bracketQ x y) = H.bracketQ (f x) (f y))
    (hs : Function.Surjective f)
    (he : ∀ x y, b₂ (f (G.bracketQ x y)) = b (G.bracketQ x y)) :
    H.ScalarCost b₂ B := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  apply Cost.map h g LinearMap.id le_rfl
  intro xs hx
  have hh : b₂ (f (G.rightWord (xs.map g))) = b (G.rightWord (xs.map g)) := by
    match xs with
    | [] | [_] => simp at hx
    | x :: y :: ys => rw [List.map_cons,rightWord_cons _ _ (by simp)]; exact he _ _
  rw [← rightWord_map f hf, List.map_map] at hh
  have heq : (⇑f ∘ ⇑g) = id := congrArg DFunLike.coe hg
  rw [heq,List.map_id] at hh
  exact hh.symm

theorem JointCost.descend (h : G.JointCost W B) (f : VecQ d →ₗ[ℚ] VecQ e)
    (hf : ∀ x y, f (G.bracketQ x y) = H.bracketQ (f x) (f y))
    (hs : Function.Surjective f) (he : W ≤ T.comap f) : H.JointCost T B := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  apply Cost.map h g (W.mapQ T f he) le_rfl
  intro xs _
  change T.mkQ (f (G.rightWord (xs.map g))) = T.mkQ _
  have heq : (⇑f ∘ ⇑g) = id := congrArg DFunLike.coe hg
  rw [← rightWord_map f hf,List.map_map,heq,List.map_id]

#print axioms JointCost.scalar
#print axioms ScalarCost.pull
#print axioms JointCost.pull
#print axioms JointCost.inf
#print axioms ScalarCost.radical
#print axioms JointCost.finrank_le
#print axioms ScalarCost.descend
#print axioms JointCost.descend
end Cyclic.Orders.Nil.Model
end
