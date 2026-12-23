import ShortSampleGroup

/-! Sampling a polynomial orbit along affine patterns. A joint lift on
the enlarged cube supplies a cube of sampled lifts; vertexwise quotient
agreement removes any dependence on how representatives were chosen. -/

noncomputable section
namespace Cyclic.Coord.Sampling
open Finset
set_option autoImplicit false

variable {d q a k : ℕ}

def merge (s : Vertex a) (t : Vertex q) : Vertex (a+q) :=
  s.map (Fin.castAddEmb q) ∪ t.map (Fin.natAddEmb a)

def left (u : Vertex (a+q)) : Vertex a := univ.filter fun i => Fin.castAdd q i ∈ u
def right (u : Vertex (a+q)) : Vertex q := univ.filter fun i => Fin.natAdd a i ∈ u

lemma left_small (u : Vertex (a+q)) : (left u).card ≤ u.card := by
  rw [← card_map (Fin.castAddEmb q)]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact (mem_filter.mp hj).2

lemma right_small (u : Vertex (a+q)) : (right u).card ≤ u.card := by
  rw [← card_map (Fin.natAddEmb a)]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact (mem_filter.mp hj).2

lemma apart (i : Fin a) (j : Fin q) : Fin.castAdd q i ≠ Fin.natAdd a j := by
  intro h
  have he : i.val = a + j.val := congrArg Fin.val h
  omega

lemma subset_merge (u : Vertex (a+q)) (s : Vertex a) (t : Vertex q) :
    u ⊆ merge s t ↔ left u ⊆ s ∧ right u ⊆ t := by
  constructor
  · intro h
    constructor
    · intro i hi
      rcases mem_union.mp (h (mem_filter.mp hi).2) with hm|hm
      · exact (mem_map' _).mp hm
      · obtain ⟨j,_,hj⟩ := mem_map.mp hm
        exact (apart i j hj.symm).elim
    · intro i hi
      rcases mem_union.mp (h (mem_filter.mp hi).2) with hm|hm
      · obtain ⟨j,_,hj⟩ := mem_map.mp hm
        exact (apart j i hj).elim
      · exact (mem_map' _).mp hm
  · rintro ⟨hs,ht⟩ i
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i
    · exact mem_union_left _ (mem_map_of_mem (Fin.castAddEmb q) (hs (mem_filter.mpr ⟨mem_univ _,hj⟩)))
    · exact mem_union_right _ (mem_map_of_mem (Fin.natAddEmb a) (ht (mem_filter.mpr ⟨mem_univ _,hj⟩)))

lemma restrict_left {f : Vertex (a+q) → ℝ} (h : BoolPoly k f) (t : Vertex q) :
    BoolPoly k (fun s => f (merge s t)) := by
  induction h with
  | term u hu r =>
    by_cases ht : right u ⊆ t
    · simpa [mono,subset_merge,ht] using BoolPoly.term (left u) ((left_small u).trans hu) r
    · simpa [mono,subset_merge,ht] using BoolPoly.const (a := a) (k := k) 0
  | add _ _ ih ig => exact ih.add ig

lemma restrict_right {f : Vertex (a+q) → ℝ} (h : BoolPoly k f) (s : Vertex a) :
    BoolPoly k (fun t => f (merge s t)) := by
  induction h with
  | term u hu r =>
    by_cases hs : left u ⊆ s
    · simpa [mono,subset_merge,hs] using BoolPoly.term (right u) ((right_small u).trans hu) r
    · simpa [mono,subset_merge,hs] using BoolPoly.const (a := q) (k := k) 0
  | add _ _ ih ig => exact ih.add ig

lemma merge_disjoint (s : Vertex a) (t : Vertex q) :
    Disjoint (s.map (Fin.castAddEmb q)) (t.map (Fin.natAddEmb a)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨l,_,rfl⟩ := mem_map.mp hi
  obtain ⟨r,_,hr⟩ := mem_map.mp hj
  exact apart l r hr.symm

variable {H K : Type} [AddCommGroup H] [AddCommGroup K]

lemma joint_affine (b : K) (L : H →+ K) (x : H) (h : Fin a → H) (v : Fin q → K)
    (s : Vertex a) (t : Vertex q) :
    affine (b + L x) (Fin.append (fun i => L (h i)) v) (merge s t) =
      affine (b + L (affine x h s)) v t := by
  simp only [affine,merge,sum_union (merge_disjoint s t),sum_map,
    Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.append_left, Fin.append_right, map_add,map_sum]
  abel

lemma joint_cube {G : Model d} {c : Vertex (a+q) → Vec d} (h : G.Cube c) :
    (cubeModel G q).Cube (fun s : Vertex a => encode G q (fun t => c (merge s t))) := by
  rw [Model.cube_iff]
  refine all_keys G q ?_
  intro i v
  change BoolPoly (wt G q (key G q i v)) _
  simp only [encode_key,wt_key]
  apply coeff_poly
  intro t
  exact restrict_left (h.boolPoly i) t

theorem sample_orbit {G : Model d} {g : K → Vec d} (hg : G.Polynomial g)
    (b : K) (L : H →+ K) (v : Fin q → K) :
    ∃ P : H → Vec (dim G q), (cubeModel G q).Polynomial P ∧
      ∀ x t, G.EquivMod (decode G q (P x) t) (g (affine (b + L x) v t)) := by
  choose c hc he using fun x => hg q (b + L x) v
  refine ⟨fun x => encode G q (c x),?_,?_⟩
  · intro a x h
    obtain ⟨u,hu,heq⟩ := hg (a+q) (b+L x) (Fin.append (fun i => L (h i)) v)
    refine ⟨_,joint_cube hu,fun s => (equiv_iff _ _ _ _).mpr ?_⟩
    intro t
    have ht : G.Cube (fun t => u (merge s t)) :=
      (G.cube_iff _).mpr fun i => restrict_right (hu.boolPoly i) s
    rw [decode_encode G q ht,decode_encode G q (hc _)]
    have hu' := heq (merge s t)
    dsimp only at hu'
    rw [joint_affine b L x h v s t] at hu'
    exact hu'.trans (he _ t).symm
  · intro x t
    dsimp only
    rw [decode_encode G q (hc x)]
    exact he x t

#print axioms joint_cube
#print axioms sample_orbit
end Cyclic.Coord.Sampling
end
