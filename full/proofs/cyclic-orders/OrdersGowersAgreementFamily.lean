import OrdersGowersAgreementMark
import OrdersGowersAgreementSample
import OrdersDescentNP

/-! A common endpoint writes the difference of two labels as the
difference of two derivative models. Both shifts are fixed within the
selected function, and its sign includes the parity of the vertex. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Start
open Finset Sharp
open Cube (len len_prod len_image len_biUnion)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k j m n r : ℕ} {H : Type} [AddCommGroup H]

def pairList (M : H → Finset (H → ℝ)) (w : Word k) (b c u : H) :=
  ((M (u-c)) ×ˢ (M (u-b))).image fun fg =>
    ((-1:ℤ)^w.card) • (fun x => fg.1 (c+x) - fg.2 (b+x))

def family (M : H → Finset (H → ℝ)) (B : Finset H) (T : Finset (Params k H))
    (Y : Word k → Finset H) :=
  univ.biUnion fun w => B.biUnion fun b => T.biUnion fun t =>
    (Y w).biUnion fun u => pairList M w b (slot w t) u

variable {B : Finset H} {T : Finset (Params k H)} {Y : Word k → Finset H}
  {M : H → Finset (H → ℝ)} {q : H → ℝ}

lemma family_size (hm : ∀ u, (M u).card ≤ 2^m)
    (hB : len B ≤ 2^r) (hT : len T ≤ 2^r) (hY : ∀ w, len (Y w) ≤ 2^r) :
    (family M B T Y).card ≤ 2^(k+(r+(r+(r+(m+m))))) := by
  have h (u : H) : len (M u) ≤ 2^m := by unfold len; exact_mod_cast hm u
  have hl : len (family M B T Y) ≤ (2:ℝ)^(k+(r+(r+(r+(m+m))))) := by
    simp only [pow_add]
    apply le_trans (len_biUnion _ _ _) (mul_le_mul_of_nonneg_right
      (show len (univ : Finset (Word k)) ≤ 2^k by
        rw [len,card_univ]; exact (words k).le) (by positivity))
    intro w _
    apply le_trans (len_biUnion _ _ _) (mul_le_mul_of_nonneg_right hB (by positivity))
    intro b _
    apply le_trans (len_biUnion _ _ _) (mul_le_mul_of_nonneg_right hT (by positivity))
    intro t _
    apply le_trans (len_biUnion _ _ _) (mul_le_mul_of_nonneg_right (hY w) (by positivity))
    intro u _
    apply (len_image _ _).trans
    rw [len_prod]
    exact mul_le_mul (h _) (h _) (Cube.len_nonneg _) (by positivity)
  unfold len at hl
  exact_mod_cast hl

lemma family_np (h : ∀ u, ∀ f ∈ M u, NP j n f) :
    ∀ f ∈ family M B T Y, NP j (n+n) f := by
  intro f hf
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hf
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp hw
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hb
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp ht
  obtain ⟨⟨F,G⟩,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨hF,hG⟩ := mem_product.mp hp
  exact (((h _ F hF).translate _).sub ((h _ G hG).translate _)).zsmul _

lemma pair_value (w : Word k) {x b c u : H}
    (hb : edge q M (x+b) (x+u)) (hc : edge q M (x+c) (x+u)) :
    ∃ f ∈ pairList M w b c u, f x = ((-1:ℤ)^w.card) • (q (x+b)-q (x+c)) := by
  simp only [edge,covered,add_sub_add_left_eq_sub] at hb hc
  obtain ⟨F,hF,he⟩ := hc
  obtain ⟨G,hG,hg⟩ := hb
  refine ⟨_,mem_image.mpr ⟨(F,G),mem_product.mpr ⟨hF,hG⟩,rfl⟩,?_⟩
  change ((-1:ℤ)^w.card) • (F (c+x) - G (b+x)) = _
  rw [add_comm c x,add_comm b x,← he,← hg,show x+c+(u-c) = x+u by abel,
    show x+b+(u-b) = x+u by abel,sub_sub_sub_cancel_left]

lemma expand {V : H → Prop} {s : H → H} {t : Params k H → Params k H}
    (hs : ∀ x, s x ∈ B) (ht : ∀ z, t z ∈ T)
    {z : Params k H} (hz : joined (edge q M) q V s t Y z) :
    ∃ A : Word k → H → ℝ, (∀ w, A w ∈ family M B T Y) ∧
      alt (fun w => q (slot w z + s (slot w z))) = ∑ w, A w (slot w z) := by
  have h (w : Word k) : ∃ f ∈ family M B T Y,
      f (slot w z) = ((-1:ℤ)^w.card) • (q (slot w z + s (slot w z)) - q (slot w (z+t z))) := by
    obtain ⟨u,hu,hb,hc⟩ := hz.2 w
    rw [Chord.slot_add] at hc ⊢
    obtain ⟨f,hf,he⟩ := pair_value w hb hc
    exact ⟨f,mem_biUnion.mpr ⟨w,mem_univ _,mem_biUnion.mpr ⟨_,hs _,mem_biUnion.mpr
      ⟨_,ht _,mem_biUnion.mpr ⟨u,hu,hf⟩⟩⟩⟩,he⟩
  choose A ha he using h
  refine ⟨A,ha,?_⟩
  have hx := hz.1.2
  unfold alt at hx ⊢
  simp only [he,smul_sub,sum_sub_distrib,hx,sub_zero]

#print axioms family_size
#print axioms family_np
#print axioms expand
end Cyclic.Orders.Agreement.Start
end
