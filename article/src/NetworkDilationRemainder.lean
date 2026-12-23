import NetworkDilationSymmetry

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable {K L : ℕ} {D : Finset V}

def popular (R : H → H → V) (L : ℕ) :=
  (univ.biUnion (fun x => values (R x))).filter (fun v =>
    Fintype.card H ≤ (L*L) * (univ.filter (fun y => v ∈ values (R y))).card)

omit [AddCommGroup V] in
lemma popular_card (R : H → H → V) (hr : ∀ x, cnt (R x) ≤ L) :
    (popular R L).card ≤ (L*L)*L := by
  let S := popular R L
  let P := fun v y => v ∈ values (R y)
  have h₁ : S.card * Fintype.card H ≤
      (L*L) * ∑ v ∈ S, (univ.filter (P v)).card := by
    rw [mul_sum]
    have he : S.card * Fintype.card H = ∑ _ ∈ S, Fintype.card H := by simp
    rw [he]
    apply sum_le_sum
    intro v hv
    have h := (mem_filter.mp hv).2
    exact h
  have h₂ : (∑ v ∈ S, (univ.filter (P v)).card) ≤ Fintype.card H * L := by
    have eq (v : V) : (univ.filter (P v)).card = ∑ y : H, if P v y then (1 : ℕ) else 0 := by
      rw [card_eq_sum_ones,sum_filter]
    simp only [eq]
    rw [sum_comm]
    have he : Fintype.card H * L = ∑ _ : H, L := by simp
    rw [he]
    apply sum_le_sum
    intro y _
    rw [← sum_filter (fun v => P v y) (fun _ => (1:ℕ)),← card_eq_sum_ones]
    apply le_trans _ (hr y)
    exact card_le_card (fun _ hv => (mem_filter.mp hv).2)
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=H))
  exact (h₁.trans (Nat.mul_le_mul_left _ h₂)).trans_eq (by ring)

omit [AddCommGroup V] in
lemma popular_value (R : H → H → V) (hs : ∀ x y, R x y = R y x)
    (x : H) {U : Finset H} (hu : Fintype.card H ≤ L*L*U.card)
    (g : H → H) (hg : Function.Injective g) (v : V) (hv : ∀ u ∈ U, R x (g u) = v) :
    v ∈ popular R L := by
  obtain ⟨u,hu'⟩ := card_pos.mp (dense_pos hu)
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,mem_univ _,?_⟩,?_⟩
  · rw [← hv u hu']
    exact Cube.value_mem _ _
  · apply hu.trans
    apply Nat.mul_le_mul_left
    rw [← card_image_of_injective U hg]
    apply card_le_card
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    apply mem_filter.mpr
    rw [← hv w hw,hs x]
    exact ⟨mem_univ _,Cube.value_mem _ _⟩

lemma common_remainder (R : H → H → V) (hs : ∀ x y, R x y = R y x)
    (hr : ∀ x, cnt (R x) ≤ L)
    (hd : ∀ x y z, Cube.defect (R x) y z ∈ D) (hc : D.card ≤ K) :
    cnt (fun t : H × H => R t.1 t.2) ≤ ((L*L)*L)*((L*L)*L)*K := by
  let U := popular R L
  have hu := popular_card R hr
  refine (card_values _ (U+U-D) ?_).trans
    (card_sub_le.trans (Nat.mul_le_mul (card_add_le.trans (Nat.mul_le_mul hu hu)) hc))
  rintro ⟨x,y⟩
  have he : cnt (fun u => (R x u,R x (y-u))) ≤ L*L :=
    (pair_values _ _).trans (Nat.mul_le_mul (hr x) (precompose _ _ (hr x)))
  obtain ⟨A,a,hA,_,h⟩ := large_atom _ he
  have h₁ := popular_value R hs x hA id Function.injective_id (R x a)
    (fun u hu => (Prod.mk.inj (h u hu)).1)
  have h₂ := popular_value R hs x hA (fun u => y-u) sub_right_injective (R x (y-a))
    (fun u hu => (Prod.mk.inj (h u hu)).2)
  have h₃ := sub_mem_sub (add_mem_add h₁ h₂) (hd x a (y-a))
  rwa [Cube.defect,add_sub_cancel,sub_sub_cancel] at h₃

variable [Module ℚ V]

def wholeRange (K L d : ℕ) := ((L*L)*L)*((L*L)*L)*(K*(2*3+1)^d)

theorem total_range (B : H → H → V) (hB : ∀ x y, B x y = B y x)
    (hD : ∀ x y z, Cube.defect (B x) y z ∈ D) (hc : D.card ≤ K)
    (P : Read d V) (β : Bil H d) (hs : ∀ x y, β x y = β y x)
    (hr : ∀ x, cnt (Err B P β x) ≤ L) :
    cnt (fun t : H × H => Err B P β t.1 t.2) ≤ wholeRange K L d := by
  let w := fun t : H × H × H =>
    rep (β t.1 t.2.1) + rep (β t.1 t.2.2) - rep (β t.1 (t.2.1+t.2.2))
  have hi (t) : Integral (w t) := by
    simp only [Integral,w,map_sub,map_add,res_rep,sub_self]
  have hb (t) : Bound ((3:ℕ):ℚ) (w t) :=
    (((rep_bound _).add (rep_bound _)).sub (rep_bound _)).mono (by norm_num)
  let D' := D - values (fun t => P (w t))
  have hD' : D'.card ≤ K*(2*3+1)^d :=
    card_sub_le.trans (Nat.mul_le_mul hc (cnt_map P (integral_count w hi hb)))
  apply common_remainder _ _ hr _ hD'
  · intro x y
    rw [Err,Err,hB,hs]
  · intro x y z
    have he := sub_mem_sub (hD x y z) (Cube.value_mem (fun t => P (w t)) (x,y,z))
    have eq : Cube.defect (Err B P β x) y z = Cube.defect (B x) y z - P (w (x,y,z)) := by
      simp only [Cube.defect,Err,w,map_sub,map_add]
      abel
    rw [eq]
    exact he

#print axioms total_range

end Cyclic.Network.Dilation
end
