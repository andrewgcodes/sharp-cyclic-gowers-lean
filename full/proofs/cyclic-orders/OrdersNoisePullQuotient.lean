import OrdersNoiseTestMask
import OrdersNetworkExactFourFinite

/-! Separate all bounded tests by a single finite
quotient. It suffices to reflect just the equalities in which
a short word equals the difference of two noise sums. -/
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


lemma map_ev (f : G →+ K) (v : Fin k → G) (w : Fin k → ℤ) :
    ev (f ∘ v) w = f (ev v w) := by
  simp only [ev,Function.comp_apply,map_sum,map_zsmul]

lemma map_draw (f : G →+ K) (Y : Fin q → G) (U : Fin q → Vec r)
    (A : Fin r → G) (a : Code q r T R) :
    draw (f ∘ Y) U (f ∘ A) a = f (draw Y U A a) := by
  rw [draw,draw,map_ev,map_ev,map_add]

lemma map_placed (f : G →+ K) {P : Fin d → G} {W : Fin e → G} {Y : Fin q → G}
    {x : G} (h : placed P W Y n x) :
    placed (f ∘ P) (f ∘ W) (f ∘ Y) n (f x) := by
  obtain ⟨i,_,_,⟨v,hv,rfl⟩,⟨w,hw,rfl⟩,he⟩ := h
  exact ⟨i,_,_,⟨v,hv,rfl⟩,⟨w,hw,rfl⟩,by rw [map_ev,map_ev,← map_add,he,map_sub];rfl⟩

lemma lift_rich {F : Ω → G} {X : α → G} {S : α → Prop}
    (f : G →+ K) (hf : ∀ k ≤ B, ∀ (v : Fin k → α) (w : Fin k → ℤ),
      (∀ i, (w i).natAbs ≤ M) → collision (f ∘ F) ((f ∘ X) ∘ v) w → collision F (X ∘ v) w)
    (h : rich B M J (f ∘ F) (f ∘ X) S) : rich B M J F X S := by
  intro k hk hk' l hl hl' v hv D h₀ hd
  apply h k hk hk' l hl hl' v hv D h₀
  intro w hw hc
  exact hd w hw (hf _ hk' v w (fun i => (hw i).le.trans hl') hc)

theorem separate [AddGroup.FG G] [Fintype Ω] [Fintype α]
    (B M : ℕ) (F : Ω → G) (X : α → G) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (f : G →+ K),
      ∀ k ≤ B, ∀ (v : Fin k → α) (w : Fin k → ℤ), (∀ i, (w i).natAbs ≤ M) →
        collision (f ∘ F) ((f ∘ X) ∘ v) w → collision F (X ∘ v) w := by
  let left (k : ℕ) (z : (Fin k → α) × Raw k M) := ev (X ∘ z.1) (intVec z.2)
  let right (k : ℕ) (z : (Fin k → Ω) × (Fin k → Ω)) :=
    (∑ i, F (z.1 i)) - ∑ i, F (z.2 i)
  let V := (range (B+1)).biUnion fun k => (univ.image (left k)) ∪ (univ.image (right k))
  obtain ⟨K,hK,hfin,f,hf⟩ := NearFour.Exact.Retain.distinguish V
  refine ⟨K,hK,hfin,f,?_⟩
  rintro k hk v w hw ⟨a,b,he⟩
  obtain ⟨c,rfl⟩ := intVec_surj w hw
  have hk' := mem_range.mpr (Nat.lt_succ_of_le hk)
  refine ⟨a,b,hf (mem_biUnion.mpr ⟨k,hk',mem_union_left _
    (mem_image_of_mem (left k) (mem_univ (v,c)))⟩) (mem_biUnion.mpr ⟨k,hk',mem_union_right _
    (mem_image_of_mem (right k) (mem_univ (a,b)))⟩) ?_⟩
  change ev (f ∘ (X ∘ v)) (intVec c) = _ at he
  rw [map_ev] at he
  rw [map_sub,map_sum,map_sum]
  exact he

#print axioms separate
#print axioms lift_rich

end Cyclic.Orders.Joint.Smoothed
end
