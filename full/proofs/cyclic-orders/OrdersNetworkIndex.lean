import ShortSampleBoolean
import OrdersModelCube

/-! Ordered coordinates of the sampling cube group. Each allowed
Boolean monomial receives one coordinate in the block of its
underlying generator, with that generator's original weight. -/

noncomputable section
namespace Cyclic.Orders.Nil.Sampling
open Finset Cyclic.Coord.Resolution
export Cyclic.Coord.Sampling (proper proper_lt coeff coeff_eq coeff_mono coeff_integral coeff_poly coeff_cross Terms expansion)
set_option autoImplicit false

variable {d : ℕ} (G : Model d) (q : ℕ)

abbrev Index := Σ i : Fin d, Terms q (G.w i)
def dim := Fintype.card (Index G q)

lemma dim_le : dim G q ≤ d * 2^q := by
  unfold dim Index
  rw [Fintype.card_sigma]
  have h (i : Fin d) : Fintype.card (Terms q (G.w i)) ≤ 2^q :=
    (Fintype.card_subtype_le _).trans_eq (by simp [Vertex])
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq (by simp)

def order : Fin (dim G q) ≃ Index G q :=
  let e := (Fintype.equivFin (Index G q)).symm
  (Tuple.sort (fun j => (e j).1)).trans e

lemma order_mono : Monotone (fun j => (order G q j).1) :=
  Tuple.monotone_sort (fun j => ((Fintype.equivFin (Index G q)).symm j).1)

def key (i : Fin d) (s : Terms q (G.w i)) : Fin (dim G q) := (order G q).symm ⟨i,s⟩

def wt (j : Fin (dim G q)) := G.w (order G q j).1

lemma wt_sorted : Monotone (wt G q) := G.sorted.comp (order_mono G q)

@[simp] lemma order_key (i : Fin d) (s : Terms q (G.w i)) : order G q (key G q i s) = ⟨i,s⟩ :=
  (order G q).apply_symm_apply _

@[simp] lemma wt_key (i : Fin d) (s : Terms q (G.w i)) : wt G q (key G q i s) = G.w i := by
  simp [wt]

lemma all_keys {P : Fin (dim G q) → Prop} (h : ∀ i s, P (key G q i s)) : ∀ j, P j := by
  intro j
  obtain ⟨⟨i,s⟩,rfl⟩ := (order G q).symm.surjective j
  exact h i s

lemma key_order {i j : Fin d} {s : Terms q (G.w i)} {t : Terms q (G.w j)}
    (h : key G q i s ≤ key G q j t) : i ≤ j := by
  simpa only [order_key] using order_mono G q h

def decode (x : Vec (dim G q)) (t : Vertex q) : Vec d :=
  fun i => ∑ s : Terms q (G.w i), x (key G q i s) * mono s.val t

def encode (f : Vertex q → Vec d) : Vec (dim G q) :=
  fun j => coeff (order G q j).2.val (fun t => f t (order G q j).1)

@[simp] lemma encode_key (f : Vertex q → Vec d) (i : Fin d) (s : Terms q (G.w i)) :
    encode G q f (key G q i s) = coeff s.val (fun t => f t i) := by
  rw [encode,order_key]

lemma decode_cube (x : Vec (dim G q)) : G.Cube (decode G q x) := by
  rw [G.cube_iff]
  intro i
  exact (Coord.BoolPoly.grading q).sum
    (f := fun s : Terms q (G.w i) => fun t => x (key G q i s) * mono s.val t)
    (fun s _ => Coord.BoolPoly.term _ s.property _)

lemma decode_encode {f : Vertex q → Vec d} (hf : G.Cube f) :
    decode G q (encode G q f) = f := by
  funext t i
  simp only [decode,encode_key]
  exact expansion (hf.boolPoly i) t

lemma encode_decode (x : Vec (dim G q)) : encode G q (decode G q x) = x := by
  funext j
  revert j
  apply all_keys
  intro i s
  rw [encode_key]
  have he : (fun t => decode G q x t i) =
      ∑ u : Terms q (G.w i), (fun t => x (key G q i u) * mono u.val t) := by
    funext t
    rw [Finset.sum_apply]
    rfl
  rw [he,map_sum]
  simp only [coeff_mono,← Subtype.ext_iff]
  simp

lemma decode_injective : Function.Injective (decode G q) :=
  Function.LeftInverse.injective (encode_decode G q)

lemma decode_integral {x : Vec (dim G q)} (hx : integral x) (t : Vertex q) :
    integral (decode G q x t) := by
  intro i
  apply IsZ.sum
  intro s
  by_cases h : s.val ⊆ t
  · rw [mono, if_pos h,mul_one]
    exact hx _
  · rw [mono, if_neg h,mul_zero]
    exact IsZ.zero

lemma encode_integral {f : Vertex q → Vec d} (hf : ∀ t, integral (f t)) :
    integral (encode G q f) := by
  intro j
  exact coeff_integral _ (fun t => hf t _)

lemma decode_add (x y : Vec (dim G q)) (t : Vertex q) :
    decode G q (x+y) t = decode G q x t + decode G q y t := by
  ext i
  simp only [decode,Pi.add_apply,add_mul,sum_add_distrib]

lemma nonzero_slot (x : Vec (dim G q)) (t : Vertex q) (i : Fin d)
    (h : decode G q x t i ≠ 0) : ∃ s, x (key G q i s) ≠ 0 := by
  by_contra! he
  exact h (by simp [decode,he])

lemma decode_axis (i : Fin d) (s : Terms q (G.w i)) (r : ℝ) (t : Vertex q) :
    decode G q (axis (key G q i s) r) t = if s.val ⊆ t then axis i r else 0 := by
  funext j
  by_cases hj : j = i
  · subst j
    have he (u : Terms q (G.w i)) : key G q i u = key G q i s ↔ u = s := by
      simp [key]
    simp only [decode,axis,he,ite_mul,zero_mul,Finset.sum_ite_eq']
    simp [mono,ite_apply]
  · have he (u : Terms q (G.w j)) : key G q j u ≠ key G q i s := by
      intro h
      exact hj (le_antisymm (key_order G q h.le) (key_order G q h.ge))
    simp [decode,axis,he,hj,ite_apply]

#print axioms dim_le
#print axioms decode_encode
#print axioms encode_decode
#print axioms decode_axis
end Cyclic.Orders.Nil.Sampling
end
