import CubeHierarchy

/-! Projection and incidence bounds. The horizontal group need not be finite. -/
noncomputable section
namespace Cyclic.Coord.Rank
open Finset Cube
open scoped Pointwise
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [DecidableEq H] [DecidableEq V]

def vertical (A : Finset (H × V)) := A.image Prod.snd

omit [AddCommGroup H] [AddCommGroup V] [DecidableEq H] in
lemma vertical_mem {A : Finset (H × V)} {x} (hx : x ∈ A) : x.2 ∈ vertical A :=
  mem_image_of_mem _ hx

omit [AddCommGroup H] [AddCommGroup V] [DecidableEq H] in
lemma vertical_nonempty {A : Finset (H × V)} (hA : A.Nonempty) : (vertical A).Nonempty :=
  hA.image _

/-- Record a projected difference by an arbitrary lift in A−A. Given a
translated graph point and the old vertical coordinate, the difference
and then the entire old point can be recovered. -/
lemma project_count (A : Finset (H × V)) :
    len A * len (vertical A - vertical A) ≤ len (A+A-A) * len (vertical A) := by
  let Y := vertical A
  have lift (t : V) (ht : t ∈ Y-Y) : ∃ g ∈ A-A, g.2 = t := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ⟨_,sub_mem_sub hx hy,rfl⟩
  choose! g hg hgt using lift
  let f := fun w : (H × V) × V => (w.1 + g w.2,w.1.2)
  have hmaps : Set.MapsTo f (↑(A ×ˢ (Y-Y))) (↑((A+A-A) ×ˢ Y)) := by
    rintro ⟨x,t⟩ hw
    obtain ⟨hx,ht⟩ := mem_product.mp hw
    obtain ⟨u,hu,v,hv,e⟩ := mem_sub.mp (hg t ht)
    apply mem_product.mpr
    refine ⟨?_,vertical_mem hx⟩
    change x + g t ∈ _
    rw [← e,← add_sub_assoc]
    exact sub_mem_sub (add_mem_add hx hu) hv
  have hinj : Set.InjOn f (↑(A ×ˢ (Y-Y))) := by
    rintro ⟨x,t⟩ hw ⟨y,u⟩ hw' he
    have hf := congrArg (fun p : (H × V) × V => p.1.2 - p.2) he
    have et : t = u := by
      simpa only [f,Prod.snd_add,hgt t (mem_product.mp hw).2,
        hgt u (mem_product.mp hw').2,add_sub_cancel_left] using hf
    subst u
    have ex : x + g t = y + g t := congrArg Prod.fst he
    rw [add_right_cancel ex]
  rw [← len_prod,← len_prod]
  exact Nat.cast_le.mpr (card_le_card_of_injOn _ hmaps hinj)

lemma project_doubling {A : Finset (H × V)} (hA : A.Nonempty) {K : ℝ} {a : ℕ}
    (hd : len (A-A) ≤ K^a * len A) :
    len (vertical A - vertical A) ≤ K^(3*a) * len (vertical A) := by
  have h := plunnecke A hA 2 1
  rw [two_nsmul,one_nsmul] at h
  have hr := (div_le_iff₀ (len_pos hA)).mpr hd
  have hc := pow_le_pow_left₀ (div_nonneg (len_nonneg _) (len_nonneg _)) hr (2+1)
  apply le_of_mul_le_mul_left _ (len_pos hA)
  calc
    _ ≤ _ := project_count A
    _ ≤ ((K^a)^3 * len A) * len (vertical A) :=
      mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hc (len_nonneg _)))
        (len_nonneg _)
    _ = _ := by rw [pow_mul']; ring

omit [DecidableEq H] [AddCommGroup H] in
lemma incidence (A : Finset (H × V)) {B : Finset V} (hB : B ⊆ vertical A) :
    len A * len B ≤ ∑ t ∈ vertical A - vertical A,
      len (A.filter fun x => x.2 - t ∈ B) := by
  let f := fun p : (H × V) × V => p.1.2 - p.2
  have hmaps : Set.MapsTo f (↑(A ×ˢ B)) (↑(vertical A - vertical A)) := by
    intro w hw
    obtain ⟨hx,hy⟩ := mem_product.mp hw
    exact sub_mem_sub (vertical_mem hx) (hB hy)
  rw [← len_prod]
  unfold len
  rw [card_eq_sum_card_fiberwise hmaps,Nat.cast_sum]
  refine sum_le_sum (fun t _ => Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,b⟩ hw
    obtain ⟨hw',he⟩ := mem_filter.mp hw
    obtain ⟨hx,hb⟩ := mem_product.mp hw'
    apply mem_filter.mpr
    refine ⟨hx,?_⟩
    change x.2 - b = t at he
    change x.2 - t ∈ B
    rwa [← he,sub_sub_cancel]
  · rintro ⟨x,b⟩ hw ⟨y,c⟩ hw' hxy
    change x = y at hxy
    subst y
    have he : x.2 - b = t := (mem_filter.mp hw).2
    have he' : x.2 - c = t := (mem_filter.mp hw').2
    rw [sub_right_inj.mp (he.trans he'.symm)]

omit [DecidableEq H] [AddCommGroup H] in
lemma popular {A : Finset (H × V)} (hA : A.Nonempty) {B : Finset V}
    (hb : B ⊆ vertical A) {R : ℝ} (hR : 0 < R)
    (hd : len (vertical A - vertical A) ≤ R * len (vertical A))
    (hsize : len (vertical A)/R^17 ≤ len B) :
    ∃ S ⊆ A, len A / R^18 ≤ len S ∧ ∃ t, ∀ x ∈ S, x.2 - t ∈ B := by
  let Y := vertical A
  have hsum : ∑ _t ∈ Y-Y, len A / R^18 ≤
      ∑ t ∈ Y-Y, len (A.filter fun x => x.2 - t ∈ B) := by
    apply le_trans _ (incidence A hb)
    rw [sum_const,nsmul_eq_mul]
    change len (Y-Y) * _ ≤ _
    calc
      _ ≤ (R * len Y) * (len A / R^18) := mul_le_mul_of_nonneg_right hd
        (div_nonneg (len_nonneg _) (by positivity))
      _ = len A * (len Y / R^17) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize (len_nonneg _)
  have hy := vertical_nonempty hA
  obtain ⟨t,_,ht⟩ := exists_le_of_sum_le (sub_nonempty.mpr ⟨hy,hy⟩) hsum
  exact ⟨_,filter_subset _ _,ht,t,fun x hx => (mem_filter.mp hx).2⟩

#print axioms project_doubling
#print axioms popular
end Cyclic.Coord.Rank
