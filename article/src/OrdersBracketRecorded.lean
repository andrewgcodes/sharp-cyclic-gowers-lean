import OrdersBracketTensor
import OrdersShortLie

/-! Recover all bracket outputs from a family of recorded forms.
Only the missing central coordinate needs separate treatment. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

open Tensor

theorem rightWord_layer_two (G : Model d) (xs : List (VecQ d)) (hx : 2 ≤ xs.length) :
    G.rightWord xs ∈ G.layerQ 2 := by
  match xs with
  | [] | [_] => simp at hx
  | x :: y :: ys =>
    rw [rightWord_cons _ _ (by simp)]
    exact G.bracketQ_layer (i := 1) (j := 1) (by simp) (by simp)

private theorem extra_coordinate {Z : Submodule ℚ (VecQ d)}
    (hW : ∀ x ∈ W, ∀ y, G.bracketQ x y = 0)
    (hZ : ∀ x ∈ Z, ∀ y, G.bracketQ x y = 0)
    {X : Type} [AddCommGroup X] [Module ℚ X] (f : VecQ d →ₗ[ℚ] X)
    (hk : ∀ x ∈ G.layerQ 2, f x = 0 → x ∈ Z)
    (hc : Cost 2 (fun xs => f (G.rightWord xs)) B) (c : VecQ d →ₗ[ℚ] ℚ) :
    G.ScalarCost c (finrank ℚ (VecQ d ⧸ W) + B) := by
  let a := G.bracketQ.flip.compr₂ c
  have h₀ (x : VecQ d) (hx : ∀ y, G.bracketQ x y = 0) : a x = 0 := by
    apply LinearMap.ext
    intro y
    change c (G.bracketQ y x) = 0
    rw [G.bracketQ_skew,hx,neg_zero,map_zero]
  obtain ⟨L,hL⟩ := factor_on (G.layerQ 2) f a
    (fun x hx h => h₀ x (hZ x (hk x hx h)))
  have hh : Cost 3 (fun xs => c (G.rightWord xs)) B := by
    apply hc.cons L
    intro x xs hx
    rw [rightWord_cons _ _ (by rintro rfl; simp at hx),hL _ (G.rightWord_layer_two xs hx)]
    rfl
  let l := W.liftQ a (fun x hx => LinearMap.mem_ker.mpr (h₀ x (hW x hx)))
  let Q : List (VecQ d) → ℚ
    | [] => 0
    | x :: xs => l (unary W.mkQ xs) x
  have h₂ : Cost 2 Q (finrank ℚ (VecQ d ⧸ W)) :=
    (cost_unary W.mkQ).cons l (by intros; rfl)
  apply h₂.merge hh
  rintro (_|⟨x,_|⟨y,_|⟨z,xs⟩⟩⟩) hx
  · simp at hx
  · simp at hx
  · change c (G.bracketQ x y) = c (G.rightWord [x,y])
    rw [rightWord_cons _ _ (by simp),rightWord_singleton]
  · simp at hx

theorem jointCost_recorded {ι : Type} [Fintype ι] {b : ι → VecQ d →ₗ[ℚ] ℚ}
    {B : ι → ℕ} {Z : Submodule ℚ (VecQ d)}
    (hW : ∀ x ∈ W, ∀ y, G.bracketQ x y = 0)
    (hZ : ∀ x ∈ Z, ∀ y, G.bracketQ x y = 0)
    (hd : finrank ℚ Z ≤ 1)
    (hk : ∀ x ∈ G.layerQ 2, (∀ i, b i x = 0) → x ∈ Z)
    (hc : ∀ i, G.ScalarCost (b i) (B i)) :
    G.JointCost W (2 * finrank ℚ (VecQ d ⧸ W) + 2 * ∑ i, B i) := by
  let f := LinearMap.pi b
  have hker : ∀ x ∈ G.layerQ 2, f x = 0 → x ∈ Z :=
    fun x hx he => hk x hx (fun i => congrFun he i)
  obtain ⟨c,hc₀⟩ := separating hd
  have h₁ : Cost 2 (fun xs => f (G.rightWord xs)) (∑ i, B i) :=
    cost_pi (F := fun i xs => b i (G.rightWord xs)) hc
  have h₂ := extra_coordinate hW hZ f hker h₁ c
  obtain ⟨M,hM⟩ := factor_on (G.layerQ 2) (f.prod c) W.mkQ (by
    intro x hx he
    have h := hc₀ x (hker x hx (congrArg Prod.fst he)) (congrArg Prod.snd he)
    rw [h,map_zero])
  have h₃ : Cost 2 (fun xs => W.mkQ (G.rightWord xs))
      ((∑ i, B i) + (finrank ℚ (VecQ d ⧸ W) + ∑ i, B i)) :=
    (h₁.prod h₂).post M le_rfl (fun xs hx => hM _ (G.rightWord_layer_two xs hx))
  exact (h₃.complete W.mkQ (by simp)).mono (by omega)

theorem jointCost_abelian (G : Model d)
    (hz : ∀ x y, G.bracketQ x y ∈ W) :
    G.JointCost W (finrank ℚ (VecQ d ⧸ W)) := by
  have h : Cost 2 (fun xs => W.mkQ (G.rightWord xs)) 0 := by
    refine ⟨Empty,inferInstance,isEmptyElim,isEmptyElim,isEmptyElim,by simp,fun xs hx => ?_⟩
    rw [Fintype.sum_empty]
    match xs with
    | [] | [_] => simp at hx
    | x :: y :: ys =>
      change W.mkQ (G.rightWord (x :: y :: ys)) = 0
      rw [rightWord_cons _ _ (by simp)]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hz _ _)
  exact h.complete W.mkQ (by simp)

#print axioms jointCost_recorded
#print axioms jointCost_abelian
end Cyclic.Orders.Nil.Model
end
