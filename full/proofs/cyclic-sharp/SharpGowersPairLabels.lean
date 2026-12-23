import SharpGowersPairSync
import SharpDenomBalanceCross

/-! Splitting an integral layer character on the pair group. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Pair
open Coord Vertical
open MeasureTheory (Measure)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d p : ℕ} (G : Model d)

variable (k : ℕ)


def frontLabel (l : Z (dim G k)) : Z d := fun i => l (Fin.castAdd _ i)

def backLabel (l : Z (dim G k)) : Z (count G 2) :=
  fun i => if h : i.val < extra G k then l (Fin.natAdd d ⟨i.val,h⟩) else 0

lemma pair_blocks (l : Z (dim G k)) (a : Horiz G) (t x : Middle G) (z : Vertical.Top G) :
    pairing l (put G k a t x z) =
      pairing (frontLabel G k l) (point G a t z) + pairing (backLabel G k l) x := by
  change (∑ i, (l i:ℝ)*put G k a t x z i) = _
  rw [Fin.sum_univ_add]
  simp only [put_left,put_right]
  apply congrArg (pairing (frontLabel G k l) (point G a t z) + ·)
  by_cases hk : k=3
  · subst k
    change (∑ i : Fin (count G 2), (l (Fin.natAdd d i):ℝ)*x i) =
      ∑ i : Fin (count G 2), (backLabel G 3 l i:ℝ)*x i
    exact Finset.sum_congr rfl fun i _ => by
      rw [backLabel,dif_pos (show i.val < extra G 3 from i.isLt)]
      rfl
  · have hz : extra G k = 0 := if_neg hk
    have : IsEmpty (Fin (extra G k)) := by rw [hz]; infer_instance
    simp [pairing,backLabel,hz]

lemma pair_put (l : Z (dim G k)) (a : Horiz G) (t x : Middle G) (z : Vertical.Top G) :
    pairing l (put G k a t x z) =
      pairing (partZ G 1 (frontLabel G k l)) a +
      (pairing (partZ G 2 (frontLabel G k l)) t + pairing (partZ G 3 (frontLabel G k l)) z) +
      pairing (backLabel G k l) x := by
  rw [pair_blocks,point,s,V,map_add,map_add,pairing_partZ,pairing_partZ,pairing_partZ]

lemma label_nonzero (L : Test (model G k)) :
    ∃ a t x z, pairing L.l (put G k a t x z) ≠ 0 := by
  by_contra! he
  exact L.ne (funext fun i => by
    obtain ⟨a,t,x,z,hi⟩ := decompose G k (axis i 1)
    have h := he a t x z
    rw [← hi] at h
    simpa [pairing,axis] using h)

lemma pair_zero {n : ℕ} (x : Vec n) : pairing 0 x = 0 := by simp [pairing]

lemma first_labels (L : Test (model G k)) (hL : L.k = 1) :
    ∃ (u : Z (count G 1)) (l : Z (count G 2)), (u ≠ 0 ∨ l ≠ 0) ∧
      ∀ a t x z, pairing L.l (put G k a t x z) = pairing u a + pairing l t := by
  have hz : partZ G 3 (frontLabel G k L.l) = 0 := by
    funext i
    apply L.support
    change wt G k (Fin.castAdd _ (place G 3 i).val) ≠ _
    rw [wt_left,(place G 3 i).property,hL]
    decide
  have hx : backLabel G k L.l = 0 := by
    funext i
    rw [backLabel]
    split
    next h =>
      apply L.support
      change wt G k (Fin.natAdd d ⟨i.val,h⟩) ≠ _
      rw [wt_right,hL]
      decide
    next => rfl
  refine ⟨partZ G 1 (frontLabel G k L.l),partZ G 2 (frontLabel G k L.l),?_⟩
  have hu (a t x z) := pair_put G k L.l a t x z
  simp only [hz,hx,pair_zero,add_zero] at hu
  refine ⟨?_,hu⟩
  by_contra! he
  obtain ⟨a,t,x,z,hn⟩ := label_nonzero G k L
  exact hn (by rw [hu,he.1,he.2,pair_zero,pair_zero,add_zero])

lemma second_labels (L : Test (model G k)) (hL : L.k = 2) :
    ∃ (l : Z (count G 2)) (u : Z (count G 3)), (l ≠ 0 ∨ u ≠ 0) ∧
      (∀ a b, pairing l (C G a b) = 0) ∧ (∀ b t, pairing u (D G b t) = 0) ∧
      ∀ a t x z, pairing L.l (put G k a t x z) = pairing l x + pairing u z := by
  have hz (r : ℕ) (hr : r < 3) : partZ G r (frontLabel G k L.l) = 0 := by
    funext i
    apply L.support
    change wt G k (Fin.castAdd _ (place G r i).val) ≠ _
    rw [wt_low G k hr,hL]
    decide
  let l := backLabel G k L.l
  let u := partZ G 3 (frontLabel G k L.l)
  have hu (a t x z) : pairing L.l (put G k a t x z) = pairing l x + pairing u z := by
    rw [pair_put,hz 1 (by decide),hz 2 (by decide),pair_zero,pair_zero,zero_add,zero_add,add_comm]
  have kill (a b : Horiz G) (t : Middle G) : pairing l (C G a b) - pairing u (D G b t) = 0 := by
    have he := L.correction_two hL (put G k a t 0 0) (put G k b 0 0 0)
    change pairing L.l (op G k _ _ - _ - _) = 0 at he
    rw [op_put,map_sub,map_sub,hu,hu,hu] at he
    simpa only [zero_add,map_zero,map_neg,sub_eq_add_neg,neg_zero,add_zero] using he
  refine ⟨l,u,?_,?_,?_,hu⟩
  · by_contra! he
    obtain ⟨a,t,x,z,hn⟩ := label_nonzero G k L
    exact hn (by rw [hu,he.1,he.2,pair_zero,pair_zero,add_zero])
  · intro a b
    simpa only [← Dlinear_apply,map_zero,sub_zero] using kill a b 0
  · intro b t
    simpa only [← Clinear_apply,map_zero,LinearMap.zero_apply,zero_sub,neg_eq_zero] using kill 0 b t

#print axioms first_labels
#print axioms second_labels

end Cyclic.Sharp.Balance.Pair
end
