import OrdersNoisePullQuotient

/-! The forward cover and the backward collision test use
opposite directions of the quotient. Afterwards pass from a
finitely generated subgroup to its ambient group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I Ω α : Type} [AddCommGroup G]
variable {d e q r n m B M R T k s : ℕ} {J L : ℝ}
variable {K : Type} [AddCommGroup K]
open NearFour.Exact.Fresh (Raw intVec intVec_surj)


lemma map_rich (f : G →+ K) {F : Ω → G} {X : α → G} {S : α → Prop}
    (h : rich B M J F X S) : rich B M J (f ∘ F) (f ∘ X) S := by
  intro k hk hk' l hl hl' v hv D h₀ hd
  apply h k hk hk' l hl hl' v hv D h₀
  rintro w hw ⟨a,b,he⟩
  refine hd w hw ⟨a,b,?_⟩
  change ev (f ∘ (X ∘ v)) w = _
  rw [map_ev,he,map_sub,map_sum,map_sum]
  rfl

lemma pull_placed (f : G →+ K) (hf : Function.Injective f)
    {P : Fin d → G} {W : Fin e → G} {Y : Fin q → G} {x : G}
    (h : placed (f ∘ P) (f ∘ W) (f ∘ Y) n (f x)) : placed P W Y n x := by
  obtain ⟨i,_,_,⟨v,hv,rfl⟩,⟨w,hw,rfl⟩,he⟩ := h
  refine ⟨i,_,_,⟨v,hv,rfl⟩,⟨w,hw,rfl⟩,hf ?_⟩
  rw [map_ev,map_ev] at he
  rw [map_sub,map_add]
  exact he

variable [Fintype I] [Nonempty I] [Fintype α]

theorem generated [AddGroup.FG G] (h : Tuning d e m n B M T R L J) (hn : 1 ≤ n)
    (P : I → Fin d → G) (W : Fin e → G) (Y : Fin q → G)
    (U : Fin q → Vec r) (hU : ∀ i, ‖U i‖ ≤ s) (A : Fin r → G) (X : α → G) :
    ∃ S, accepted m n P W Y X S ∧
      rich B M J (draw Y U A : Alphabet q r B T s → G) X S := by
  obtain ⟨K,hK,hfin,f,hf⟩ := separate B M (draw Y U A : Alphabet q r B T s → G) X
  obtain ⟨S,hS,hr⟩ := finite h hn (fun i => f ∘ P i) (f ∘ W) (f ∘ Y) U hU (f ∘ A) (f ∘ X)
  refine ⟨S,hS.trans (Cube.pr_mono fun a ha x hx => ha x (fun i => map_placed f (hx i))),
    lift_rich f hf ?_⟩
  rw [show (f ∘ (draw Y U A : Alphabet q r B T s → G)) =
    draw (f ∘ Y) U (f ∘ A) from funext fun a => (map_draw f Y U A a).symm]
  exact hr

theorem arbitrary_group (h : Tuning d e m n B M T R L J) (hn : 1 ≤ n)
    (P : I → Fin d → G) (W : Fin e → G) (Y : Fin q → G)
    (U : Fin q → Vec r) (hU : ∀ i, ‖U i‖ ≤ s) (A : Fin r → G) (X : α → G) :
    ∃ S, accepted m n P W Y X S ∧
      rich B M J (draw Y U A : Alphabet q r B T s → G) X S := by
  let E : (I × Fin d) ⊕ Fin e ⊕ Fin q ⊕ Fin r ⊕ α → G :=
    Sum.elim (fun z => P z.1 z.2) (Sum.elim W (Sum.elim Y (Sum.elim A X)))
  let V := univ.image E
  let H := AddSubgroup.closure (V : Set G)
  let lift (i) : H := ⟨E i,AddSubgroup.subset_closure (mem_image_of_mem E (mem_univ i))⟩
  let P' (i : I) (j : Fin d) := lift (.inl (i,j))
  let W' (i : Fin e) := lift (.inr (.inl i))
  let Y' (i : Fin q) := lift (.inr (.inr (.inl i)))
  let A' (i : Fin r) := lift (.inr (.inr (.inr (.inl i))))
  let X' (i : α) := lift (.inr (.inr (.inr (.inr i))))
  obtain ⟨S,hS,hr⟩ := generated h hn P' W' Y' U hU A' X'
  refine ⟨S,hS.trans (Cube.pr_mono ?_),?_⟩
  · intro a ha x hx
    exact ha x (fun i => pull_placed H.subtype Subtype.val_injective (hx i))
  have hh := map_rich H.subtype hr
  rw [show (H.subtype ∘ (draw Y' U A' : Alphabet q r B T s → H)) =
    draw Y U A from funext fun a => (map_draw H.subtype Y' U A' a).symm] at hh
  exact hh

#print axioms generated
#print axioms arbitrary_group

end Cyclic.Orders.Joint.Smoothed
end
