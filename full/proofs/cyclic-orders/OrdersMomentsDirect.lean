import OrdersMomentsStar

/-! At the two integral endpoints subtract the diagonal pointwise.
Only the highest alternating remainder enters the lower list. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Propagate
variable {k d e L M a b : ℕ} {H : Type} [AddCommGroup H]

lemma TopData.mono {F v : Fin d → H → ℝ} {w : Fin d → Params k H → Word k → ℤ}
    (h : TopData k e L F v w) (hl : L ≤ M) : TopData k e M F v w :=
  ⟨h.1.trans hl,fun j => ⟨(h.2 j).1.mono hl,(h.2 j).2.1.mono hl,
    fun c t => ((h.2 j).2.2 c t).trans (pow_le_pow_right₀ (by norm_num) hl)⟩⟩

namespace Reduce

def diagonal (F v : Fin d → H → ℝ) (x : H) := ∑ j, v j x * F j x

lemma diagonal_at {F v : Fin d → H → ℝ} {w : Fin d → Params k H → Word k → ℤ}
    (he : 1 ≤ e) (hke : k ≤ e+1) (h : TopData k e L F v w) (x : H) :
    N e (L+L) (univ.image F) {x} (diagonal F v x) := by
  choose z hz hb using fun j => (h.2 j).2.1.isInteger (by omega) x
  have hd := h.1.trans (le_two _)
  simp only [diagonal,hz]
  exact N.of_sum (by simpa using hd) (fun j _ => hb j)
    (fun j hj => mem_image_of_mem _ hj) (fun _ _ => (Span.atom (mem_singleton_self _)).mono he)

lemma diagonal_error {F v : Fin d → H → ℝ} {w : Fin d → Params k H → Word k → ℤ}
    (hke : k ≤ e+1) (h : TopData k e L F v w) {D : Finset (H → ℝ)}
    (hc : Controls e L M (univ.image F) D) (hL : e+2 ≤ L) (c : Params k H)
    (hs : ∀ j, Star e (w j c) (v j) c) :
    N (e-1) (L+(L+1+M)) D (points c)
      (topValue F w c - alt (fun t => diagonal F v (slot t c))) := by
  have hh (j) := one_top (hs j) hke (h.2 j).2.1 ((h.2 j).2.2 c) hc hL
    (mem_image_of_mem F (mem_univ j))
  have heq : alt (fun t => diagonal F v (slot t c)) =
      ∑ j, alt (fun t => v j (slot t c) * F j (slot t c)) := by
    simp only [alt,diagonal,smul_sum]
    rw [sum_comm]
  rw [topValue,heq,← sum_sub_distrib]
  exact N.sum (by simpa using h.1.trans (le_two _)) fun j _ => hh j

lemma direct_at {F v : Fin d → H → ℝ} {w : Fin d → Params k H → Word k → ℤ}
    (hke : k ≤ e+1) (h : TopData k e L F v w) {J D : Finset (H → ℝ)}
    (hc : Controls e L M (univ.image F) D) (hL : e+2 ≤ L) (c : Params k H) (g : H → ℝ)
    (hs : ∀ j, Star e (w j c) (v j) c)
    (hg : N (e-1) L J (points c) (alt (fun t => g (slot t c)) - topValue F w c)) :
    Good (e-1) (L+(L+1+M)+1) (J∪D) (g-diagonal F v) c := by
  have h₁ := hg.weaken le_rfl (Nat.le_add_right _ (L+1+M))
    (subset_union_left (s₂ := D)) (Subset.refl _)
  have h₂ := (diagonal_error hke h hc hL c hs).weaken le_rfl le_rfl
    (subset_union_right (s₁ := J)) (Subset.refl _)
  have hsum := h₁.add h₂
  rw [sub_add_sub_cancel] at hsum
  unfold Good
  simp only [alt,Pi.sub_apply,smul_sub,sum_sub_distrib]
  exact hsum

end Reduce

set_option maxHeartbeats 350000 in
theorem common_direct {e k a b : ℕ} (he : 1 ≤ e) (_hk : 1 ≤ k) (hke : k ≤ e+1)
    (hf : CommonFaces e k a b) : CommonDirect e k a b := by
  obtain ⟨c,hc,step⟩ := hf
  obtain ⟨r,hr,hierarchy⟩ := Reduce.hierarchy e he
  let m := fun L : ℕ => L^c + (e+2)
  have hm : Rate m := (Rate.self.pow c).add (.const _)
  obtain ⟨s,hs,rate⟩ := (hm.add ((hm.add (.const 1)).add (hm.pow r))).add (.const 1)
  let C := max c s
  have hC : c ≤ C := le_max_left _ _
  refine ⟨C,hc.trans hC,?_⟩
  intro L hL
  have hcL : L ≤ L^c := le_pow hc
  have hdim : L^c ≤ m L := Nat.le_add_right _ _
  have hM : 2 ≤ m L := hL.trans (hcL.trans hdim)
  have ha : m L + (m L + 1 + (m L)^r) + 1 ≤ L^C :=
    (rate L hL).trans (Nat.pow_le_pow_right (by omega) (le_max_right c s))
  obtain ⟨P,hP⟩ := step L hL
  refine ⟨P,?_⟩
  intro p _ hp η hη hsmall U hu g hg
  let dec : DecidableEq (Domain p a b → ℝ) := fun x y => Classical.propDecidable (x = y)
  have hη' : 0 ≤ η := (eps_pos _).le.trans hη
  have hcost := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hC) hη'
  obtain ⟨d,F,v,w,hf,J,hJ,hgood⟩ := hP hp hη (hcost.trans hsmall) hu g hg
  have htop := hf.mono hdim
  have hF : Dict e (m L) (univ.image F) := by
    refine ⟨card_image_le.trans (by simpa using htop.1),?_⟩
    intro f h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (htop.2 j).1
  obtain ⟨D,hD,hctrl⟩ := hierarchy hM hF
  refine ⟨univ.image F,hF.mono (m := L^C) (by omega),Reduce.diagonal F v,
    fun x => (Reduce.diagonal_at he hke htop x).mono (m := L^C) (by omega),J∪D,⟨?_,?_⟩,?_⟩
  · exact (card_union_le _ _).trans (le_trans (Nat.add_le_add hJ.1 hD.1) (by omega))
  · intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact (hJ.2 z hz).mono (by omega)
    · exact (hD.2 z hz).mono (by omega)
  · refine (pr_mono ?_).trans (hgood.trans hcost)
    intro q hq h
    have hshift := Reduce.direct_at hke htop hctrl (show e+2 ≤ m L from Nat.le_add_left _ _) q g h.1 (h.2.mono hdim)
    unfold Good at hshift
    exact hq (hshift.mono ha)

#print axioms common_direct
end Cyclic.Orders.Agreement
end
