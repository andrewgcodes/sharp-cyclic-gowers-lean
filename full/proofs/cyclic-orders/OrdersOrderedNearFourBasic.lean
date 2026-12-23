import OrdersOrderedNearFourDefs
import OrdersOrderedAtom
import U3LinkCoordinates
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

variable {H W : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [AddCommGroup W]

theorem Regular.map {f : H → V} (hf : Regular n f) (L : V →+ W) :
    Regular n (fun x => L (f x)) := by
  have h : defect (fun x => L (f x)) = L ∘ defect f := by
    funext p
    simp only [defect,Function.comp_apply,map_add,map_sub]
  rw [Regular,h,Cube.values,← image_image]
  exact card_image_le.trans hf

theorem Lifts.pad {Z : ZMod p → Vec r} (h : Lifts n Z) (h1 : r ≤ s) (h2 : s ≤ n) :
    ∃ Z' : ZMod p → Vec s, Lifts n Z' ∧ ∃ π : Vec s →ₗ[ℝ] Vec r, ∀ x, π (Z' x) = Z x := by
  let e := Fin.castLE h1
  let L : Vec r →ₗ[ℝ] Vec s :=
    LinearMap.pi fun i => if h : i.val < r then LinearMap.proj (⟨i.val,h⟩ : Fin r) else 0
  have hL (x) (i : Fin s) : L x i = if h : i.val < r then x ⟨i.val,h⟩ else 0 := by
    simp only [L,LinearMap.pi_apply]
    split <;> rfl
  refine ⟨fun x => L (Z x),⟨h2,?_,?_,@fun _ => h.regular.map L.toAddMonoidHom⟩,
    LinearMap.pi (fun i => LinearMap.proj (e i)),?_⟩
  · intro x i
    rw [hL]
    split
    · exact h.bound _ _
    · rw [abs_zero];positivity
  · intro i
    by_cases hi : i.val < r
    · obtain ⟨b,hb⟩ := h.character ⟨i.val,hi⟩
      exact ⟨b,fun x => by rw [hL,dif_pos hi];exact hb _⟩
    · exact ⟨0,fun x => ⟨0,by simp [hL,hi]⟩⟩
  · intro x;funext i
    change L (Z x) (e i) = _
    rw [hL,dif_pos (show (e i).val < r from i.isLt)]
    rfl

namespace GraphLift
variable [NeZero p]

theorem len_pr {S : Finset (ZMod p)} :
    eps n ≤ pr (fun x => x ∈ S) ↔ (p:ℝ)/2^n ≤ len S := by
  rw [Cube.le_pr,eps,one_div,inv_mul_eq_div]
  simp [Counting.num,Counting.size,len,ZMod.card]

omit [NeZero p] in
theorem len_card_iff {X : Type} (S : Finset X) :
    len S ≤ 2^n ↔ S.card ≤ 2^n := by
  unfold len
  norm_cast

omit [NeZero p] in
theorem ordered_regular {f : H → V} : Regular n f ↔ Ordered.Regular n f := by
  constructor
  · intro h
    let T := Cube.values (defect f)
    have he : T.Nonempty := ⟨_,Cube.value_mem (defect f) (0,0)⟩
    have ht : Nonempty ↥T := he.to_subtype
    obtain ⟨d,hd⟩ := Ordered.decode (l := n) (X := ↥T)
      (by rw [Counting.size,Fintype.card_coe];exact_mod_cast (show T.card ≤ 2^n from h))
    refine ⟨fun i => (d i).val,fun x y => ?_⟩
    obtain ⟨i,hi⟩ := hd ⟨_,Cube.value_mem (defect f) (x,y)⟩
    exact ⟨i,by simp only [hi];rfl⟩
  · rintro ⟨P,hP⟩
    have h : Cube.values (defect f) ⊆ univ.image P := by
      intro v hv
      obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hv
      obtain ⟨i,hi⟩ := hP x y
      exact mem_image.mpr ⟨i,mem_univ _,hi.symm⟩
    exact (card_le_card h).trans (card_image_le.trans (by simp [Ordered.Idx]))

end GraphLift
end Cyclic.Orders.NearFour
end
