import OrdersPromoteShift
import OrdersPromoteSingle

/-! Uniform face shifts of arbitrary mixed continuous integrals. The
step of the model stays fixed as the number of free axes decreases. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {d j a n B : ℕ} (G : Model d)

lemma free_face (s t : Vertex (a+1)) (hst : Disjoint s t) (hcard : s.card+t.card < a+1) :
    ∃ (σ : Equiv.Perm (Fin (a+1))) (u v : Vertex a), Disjoint u v ∧
      u.card+v.card = s.card+t.card ∧ σ.finsetCongr s = lower 0 u ∧ σ.finsetCongr t = lower 0 v := by
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card (s := s ∪ t)
    (t := univ) (by rw [card_union_of_disjoint hst,card_univ,Fintype.card_fin]; exact hcard)
  let σ := Equiv.swap i 0
  have hσ (b : Vertex (a+1)) (hb : i ∉ b) :
      σ.finsetCongr b = lower 0 (eraseAt 0 (σ.finsetCongr b)) := by
    rw [lower_eraseAt,erase_eq_of_notMem]
    intro hz
    obtain ⟨w,hw,he⟩ := mem_map.mp hz
    have hw' : w = i := σ.injective (he.trans (Equiv.swap_apply_left i 0).symm)
    exact hb (hw' ▸ hw)
  have hs := hσ s (fun h => hi (mem_union_left _ h))
  have ht := hσ t (fun h => hi (mem_union_right _ h))
  refine ⟨σ,_,_,?_,?_,hs,ht⟩
  · have hd : Disjoint (σ.finsetCongr s) (σ.finsetCongr t) := (disjoint_map _).mpr hst
    rw [hs,ht] at hd
    exact (disjoint_map _).mp hd
  rw [← lower_card 0 (eraseAt 0 _),← lower_card 0 (eraseAt 0 _),← hs,← ht]
  simp only [Equiv.finsetCongr_apply,card_map]

lemma lower_face (s t w : Vertex a) (e : Vec d) :
    face (lower 0 s) (lower 0 t) e (lower 0 w) = face s t e w := by
  simp only [face,lower,map_subset_map,disjoint_map]

lemma upper_face (s t w : Vertex a) (e : Vec d) :
    face (lower 0 s) (lower 0 t) e (upper 0 w) = face s t e w := by
  simp only [face,upper,subset_insert_iff_of_notMem (lower_omit 0 s),
    disjoint_insert_right,lower_omit,not_false_eq_true,true_and]
  simp only [lower,map_subset_map,disjoint_map]

theorem uniform_face (hj : 3 ≤ j) (hk : j-1 ≤ G.step) (ih : FaceLower j (n*2^j) B)
    {e : Vec d} (he : G.log e ∈ realSpace (G.faceSpace j B))
    (s t : Vertex a) (hst : Disjoint s t) (hcard : s.card+t.card = j) :
    G.Changes (face s t e) (2*eps n) := by
  have hle : j ≤ a := by
    rw [← hcard,← card_union_of_disjoint hst]
    simpa using card_le_univ (s ∪ t)
  induction a,hle using Nat.le_induction generalizing d with
  | base => exact fun _ hc hf => G.mixed_single hj hk ih he s t hst hcard hc hf
  | succ a hle rec =>
    obtain ⟨σ,u,v,huv,hc,hs,ht⟩ := free_face s t hst (by omega)
    apply Changes.of_permute σ
    rw [permute_face,hs,ht]
    apply Pair.pair_changes (fun w => lower_face u v w e) (fun w => upper_face u v w e)
    intro z
    have hz := rec (Pair.H G) hk (Pair.twist_face G z he) u v huv (hc.trans hcard)
    have ht0 : Pair.twistPair G z 0 = 0 := by
      apply Pair.joint_injective G <;> simp [Pair.twist_right]
    simpa only [face,apply_ite (Pair.twistPair G z),ht0] using! hz

#print axioms uniform_face
end Cyclic.Orders.Nil.Model
end
