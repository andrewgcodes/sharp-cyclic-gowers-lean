import SharpNetworkBand
import U3GowersBSG

/-! A band gives ordinary additive energy and preserves original mass
on any subset selected by subsequent cardinality arguments. -/

noncomputable section
namespace Cyclic.Sharp
open Finset
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

namespace Quad
variable {ι : Type} [Fintype ι] {d n : ℕ} {lab : ι → Z d} {w : ι → ℝ} {t : ℝ}

open Cube (len len_nonneg len_pos)
variable {f : Four ι → ℝ} {I : Finset ι} {S : Finset (Four ι)}

lemma Data.flat (h : Data lab w f) (ht : 0 < t) {a : ι} (he : I = band (t^2) w a)
    (hm : t^2 ≤ weight w I) :
    ∀ i ∈ I, t^6 ≤ len I * w i ∧ (t^4 * len I) * w i ≤ 1 := by
  have hc (i j) (hi : i ∈ I) (hj : j ∈ I) : Close (t^4) (w i) (w j) := by
    rw [he] at hi hj
    rw [show t^4 = (t^2)^2 by ring]
    exact (Close.flip (mem_filter.mp hi).2).trans (mem_filter.mp hj).2 (sq_nonneg _)
  intro i hi
  constructor
  · calc
      _ = t^4 * t^2 := by ring
      _ ≤ t^4 * weight w I := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ ∑ _ ∈ I, w i := by
        rw [weight,mul_sum]
        exact sum_le_sum fun j hj => (hc i j hi hj).2
      _ = len I * w i := by rw [sum_const,nsmul_eq_mul]; rfl
  · calc
      _ = ∑ _ ∈ I, t^4 * w i := by rw [sum_const,nsmul_eq_mul,len]; ring
      _ ≤ weight w I := sum_le_sum fun j hj => (hc i j hi hj).1
      _ ≤ 1 := h.w_le _

lemma energy_inj (h : Data lab w f) (hs : S ⊆ edges f) (hi : ∀ x ∈ S, Within I x) :
    S.card ≤ (I.image lab).addEnergy (I.image lab) := by
  unfold addEnergy
  apply card_le_card_of_injOn (fun x => ((lab x.1,lab x.2.1),(lab x.2.2.2,lab x.2.2.1)))
  · intro x hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hi x hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem lab h₁,mem_image_of_mem lab h₂⟩,mem_product.mpr
      ⟨mem_image_of_mem lab h₄,mem_image_of_mem lab h₃⟩⟩,?_⟩
    have he := h.is_edge (hs hx)
    unfold equation at he
    change lab x.1 + lab x.2.2.2 = lab x.2.1 + lab x.2.2.1
    rw [← sub_eq_zero,show lab x.1 + lab x.2.2.2 - (lab x.2.1 + lab x.2.2.1) =
      lab x.1 - lab x.2.1 - lab x.2.2.1 + lab x.2.2.2 by abel]
    exact he
  · intro x _ y _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (h.inj e.1.1) (Prod.ext (h.inj e.1.2) (Prod.ext (h.inj e.2.2) (h.inj e.2.1)))

lemma count_energy (h : Data lab w f) (ht : 0 < t) (hs : S ⊆ edges f)
    (hm : t^2 ≤ ∑ x ∈ S, f x) (hi : ∀ x ∈ S, Within I x)
    (hw : ∀ i ∈ I, (t^4 * len I)*w i ≤ 1) :
    t^14 * len (I.image lab)^3 ≤ ((I.image lab).addEnergy (I.image lab) : ℝ) := by
  let u := t^4 * len I
  have hu : 0 ≤ u := mul_nonneg (by positivity) (len_nonneg _)
  have hb (x) (hx : x ∈ S) : u^3 * f x ≤ 1 := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hi x hx
    calc
      _ ≤ u^3 * product w (fourth x) := mul_le_mul_of_nonneg_left (h.cap₄ x) (by positivity)
      _ = u*w x.1 * (u*w x.2.1) * (u*w x.2.2.1) := by unfold product fourth; ring
      _ ≤ 1 := mul_le_one₀ (mul_le_one₀ (hw _ h₁) (mul_nonneg hu (h.nn _)) (hw _ h₂))
        (mul_nonneg hu (h.nn _)) (hw _ h₃)
  calc
    _ = u^3 * t^2 := by unfold u len; rw [card_image_of_injective _ h.inj]; ring
    _ ≤ u^3 * ∑ x ∈ S, f x := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ ∑ _ ∈ S, (1:ℝ) := by rw [mul_sum]; exact sum_le_sum hb
    _ = S.card := by simp
    _ ≤ _ := Nat.cast_le.mpr (energy_inj h hs hi)

lemma inherit_mass (h : Data lab w f) (hw : ∀ i ∈ I, t^6 ≤ len I * w i)
    {W : Finset (Z d)} (hW : W ⊆ I.image lab) :
    len W * t^6 ≤ len (I.image lab) * ∑ i, if lab i ∈ W then w i else 0 := by
  let J := univ.filter (fun i => lab i ∈ W)
  have hj : J ⊆ I := by
    intro i hi
    obtain ⟨j,hj,he⟩ := mem_image.mp (hW (mem_filter.mp hi).2)
    exact h.inj he ▸ hj
  have he : J.image lab = W := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hi).2
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hW hz)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩
  have he' : len W = (J.card:ℝ) := by rw [← he,len,card_image_of_injective _ h.inj]
  rw [he',← nsmul_eq_mul,← sum_const,← sum_filter]
  rw [show len (I.image lab) = len I by unfold len; rw [card_image_of_injective _ h.inj],mul_sum]
  exact sum_le_sum (fun i hi => hw i (hj hi))

theorem Data.band_energy (h : Data lab w f) (ht : 0 < t) (ht' : t ≤ 1) (hh : 6*t ≤ ∑ x, f x) :
    ∃ A ⊆ univ.image lab, A.Nonempty ∧ t^14 * len A^3 ≤ (A.addEnergy A:ℝ) ∧
      ∀ W ⊆ A, len W * t^6 ≤ len A * ∑ i, if lab i ∈ W then w i else 0 := by
  obtain ⟨a,S,hs,hm,hi⟩ := h.select ht ht' hh
  let I := band (t^2) w a
  have hwt := hm.trans (h.one_slot hs (I := I) (fun x hx => (hi x hx).1))
  have hw := h.flat ht (a := a) (I := I) rfl hwt
  have hn : I.Nonempty := by
    by_contra hn
    rw [weight,not_nonempty_iff_eq_empty.mp hn,sum_empty] at hwt
    exact (pow_pos ht _).not_ge hwt
  exact ⟨I.image lab,image_mono _ (subset_univ _),hn.image _,
    count_energy h ht hs hm hi (fun i h => (hw i h).2),
    fun _ hw' => inherit_mass h (fun i h => (hw i h).1) hw'⟩

#print axioms Data.band_energy

end Quad
end Cyclic.Sharp
end
