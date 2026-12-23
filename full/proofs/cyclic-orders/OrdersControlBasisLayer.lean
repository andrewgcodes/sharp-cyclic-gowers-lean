import OrdersControlBasisChangeModel

/-! Restrict the integer character to its single weight, and extend
a unimodular basis change there by the identity on all other weights. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sharp (Z)
open Sharp.Vertical (pairing integral_sum unit_expansion)
set_option autoImplicit false
variable {d : ℕ}

namespace SliceBasis
variable (G : Model d) (k : ℕ)

abbrev Ix (G : Model d) (k : ℕ) := {i : Fin d // G.w i = k}
def count := Fintype.card (Ix G k)
def place : Fin (count G k) ≃ Ix G k := (Fintype.equivFin _).symm

def part : Vec d →ₗ[ℝ] Vec (count G k) :=
  LinearMap.funLeft ℝ ℝ fun i => (place G k i).val

def lift : Vec (count G k) →ₗ[ℝ] Vec d where
  toFun x i := if h : G.w i = k then x ((place G k).symm ⟨i,h⟩) else 0
  map_add' x y := by funext i;by_cases h : G.w i = k <;> simp [h]
  map_smul' r x := by funext i;by_cases h : G.w i = k <;> simp [h]

lemma part_apply (x : Vec d) (i : Fin (count G k)) : part G k x i = x (place G k i).val := rfl

lemma lift_apply (x : Vec (count G k)) (i : Fin d) :
    lift G k x i = if h : G.w i = k then x ((place G k).symm ⟨i,h⟩) else 0 := rfl

lemma lift_at (x : Vec (count G k)) (i : Fin (count G k)) :
    lift G k x (place G k i).val = x i := by
  rw [lift_apply,dif_pos (place G k i).property];simp

lemma part_lift (x : Vec (count G k)) : part G k (lift G k x) = x :=
  funext (lift_at _ _ _)

lemma lift_part (x : Vec d) (i : Fin d) (h : G.w i = k) :
    lift G k (part G k x) i = x i := by
  rw [lift_apply,dif_pos h,part_apply,Equiv.apply_symm_apply]

lemma integral_lift {x : Vec (count G k)} (hx : integral x) : integral (lift G k x) := by
  intro i
  rw [lift_apply]
  split
  · exact hx _
  exact ⟨0,by simp⟩

lemma integral_part {x : Vec d} (hx : integral x) : integral (part G k x) := fun i => hx (place G k i).val

variable {k} in
lemma lift_off (x : Vec (count G k)) {i : Fin d} (h : G.w i ≠ k) : lift G k x i = 0 :=
  dif_neg h

lemma lift_axis (i : Fin (count G k)) :
    lift G k (axis i 1) = axis (place G k i).val 1 := by
  funext j
  by_cases hj : G.w j = k
  · obtain ⟨b,hb⟩ := (place G k).surjective ⟨j,hj⟩
    have he := congrArg Subtype.val hb
    change (place G k b).val = j at he
    rw [← he,lift_at];simp only [axis,Subtype.val_inj,(place G k).injective.eq_iff]
  have hne : j ≠ (place G k i).val := fun h => hj (h ▸ (place G k i).property)
  rw [lift_off G _ hj,axis,if_neg hne]

variable (E : Vec (count G k) ≃ₗ[ℝ] Vec (count G k))

def act : Vec d →ₗ[ℝ] Vec d :=
  LinearMap.id - (lift G k).comp (part G k) +
    (lift G k).comp (E.toLinearMap.comp (part G k))

lemma act_apply (x : Vec d) : act G k E x =
    x - lift G k (part G k x) + lift G k (E (part G k x)) := rfl

lemma act_part (x : Vec d) : part G k (act G k E x) = E (part G k x) := by
  rw [act_apply,map_add,map_sub,part_lift,part_lift,sub_self,zero_add]

lemma act_inv (x : Vec d) : act G k E.symm (act G k E x) = x := by
  rw [act_apply G k E.symm,act_part,E.symm_apply_apply,act_apply,add_sub_cancel_right,
    sub_add_cancel]

def change : Vec d ≃ₗ[ℝ] Vec d :=
  LinearEquiv.ofLinearMap (act G k E) (act G k E.symm) (LinearMap.ext (act_inv G k E.symm))
    (LinearMap.ext (act_inv G k E))

lemma act_off (x : Vec d) (i : Fin d) (hi : G.w i ≠ k) : act G k E x i = x i := by
  rw [act_apply,Pi.add_apply,Pi.sub_apply,lift_off G _ hi,lift_off G _ hi,sub_zero,add_zero]

lemma act_axis (i : Fin d) (hi : G.w i ≠ k) : act G k E (axis i 1) = axis i 1 := by
  have he : part G k (axis i 1) = 0 := by
    funext j
    rw [part_apply,axis,if_neg]
    · rfl
    intro he
    exact hi (he ▸ (place G k j).property)
  rw [act_apply,he,map_zero,map_zero,map_zero,sub_zero,add_zero]

lemma act_block (hint : ∀ x, integral x → integral (E x)) : Block G (act G k E) := by
  constructor
  · intro x hx
    have hp := integral_part G k hx
    exact integral_sum (hx.sub (integral_lift G k hp)) (integral_lift G k (hint _ hp))
  intro i j he
  by_cases hi : G.w i = k
  · rw [act_off G k E _ j (by omega)]
    exact if_neg (ne_of_apply_ne G.w he)
  rw [act_axis G k E i hi]
  exact if_neg (ne_of_apply_ne G.w he)
end SliceBasis

namespace Test
open SliceBasis
variable {G : Model d} (L : Test G)

def row : Z (count G L.k) := fun i => L.l (place G L.k i).val

lemma row_ne : L.row ≠ 0 := by
  intro he
  refine L.ne (funext fun i => ?_)
  by_cases hi : G.w i = L.k
  · have h := congrFun he ((place G L.k).symm ⟨i,hi⟩)
    simpa only [row,Equiv.apply_symm_apply,Pi.zero_apply] using h
  exact L.support i hi

lemma row_pair (x : Vec d) : pairing L.l x = pairing L.row (part G L.k x) := by
  have he : pairing L.l x = pairing L.l (lift G L.k (part G L.k x)) := by
    change (∑ i, (L.l i : ℝ)*_) = ∑ i, (L.l i : ℝ)*_
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : G.w i = L.k
    · rw [lift_part _ _ _ _ hi]
    simp [L.support i hi]
  rw [he,← unit_expansion (part G L.k x)]
  simp only [map_sum,map_smul,lift_axis]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [pairing,axis,row]

end Test
#print axioms SliceBasis.act_block
#print axioms Test.row_pair
end Cyclic.Orders.Nil.Balance
