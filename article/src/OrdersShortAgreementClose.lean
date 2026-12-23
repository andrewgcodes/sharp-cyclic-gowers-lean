import OrdersShortAgreementTower
import OrdersCoordHierarchy
import OrdersDescentNPBasic

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

namespace Propagate
variable {F D J : Finset (H → ℝ)}

lemma of_matrix {r : ℕ} {A : Fin r → H → ℝ} (hr : r ≤ L)
    (ha : ∀ i, A i ∈ D) (q : Params k H)
    (z : Word k → Fin r → ℤ) (hz : ∀ w i, |z w i| ≤ (2:ℤ)^L) :
    Span (evals D q) (2^(k+(L+L))) (∑ w, ∑ i, (z w i:ℝ)*A i (slot w q)) := by
  have h (w : Word k) (i : Fin r) : Span (evals D q) (2^L)
      ((z w i:ℝ)*A i (slot w q)) := by
    rw [← zsmul_eq_mul]
    have h₀ : A i (slot w q) ∈ evals D q :=
      mem_image.mpr ⟨(A i,w),mem_product.mpr ⟨ha i,mem_univ _⟩,rfl⟩
    apply ((Span.atom h₀).zsmul _).mono
    rw [mul_one]
    exact_mod_cast (show ((z w i).natAbs:ℤ) ≤ (2:ℤ)^L by simpa using hz w i)
  refine (Span.sum (s := univ) (fun w _ => Span.sum (s := univ) (fun i _ => h w i))).mono ?_
  simp only [card_univ,Word,Fintype.card_finset,Fintype.card_fin,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hr.trans (le_two _)))

lemma low_alt (q : Params k H) {f : H → ℝ} (hf : f ∈ D) :
    Span (evals D q) (2^k) (delta f q.1 q.2) := by
  have h (w : Word k) : Span (evals D q) 1 (((-1:ℤ)^w.card) • f (slot w q)) := by
    have h₀ : f (slot w q) ∈ evals D q :=
      mem_image.mpr ⟨(f,w),mem_product.mpr ⟨hf,mem_univ _⟩,rfl⟩
    simpa using (Span.atom h₀).zsmul ((-1)^w.card)
  simpa only [delta,alt,Prod.mk.eta,card_univ,Word,Fintype.card_finset,Fintype.card_fin,mul_one] using
    Span.sum (s := univ) (fun w _ => h w)

lemma lower (e : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {L : ℕ} {F : Finset (H → ℝ)},
      2 ≤ L → Dict (e+1) L F →
        ∃ D, Dict e (L^C) D ∧ Chain e (L^C) F D := by
  obtain ⟨a,ha,hh⟩ := NP.hierarchy (e+1) (e+2) (by omega) (by omega)
  obtain ⟨C,hC,hb⟩ := ((Rate.self.mul (Rate.self.pow a)).add
    ((Rate.const (e+2)).add ((Rate.self.pow a).add (Rate.self.pow a))))
  refine ⟨C,hC,?_⟩
  intro H inst L F hL hF
  choose r hr A hnp he using fun f : ↥F => hh hL (hF.2 _ f.property)
  let D := (univ : Finset ↥F).biUnion (fun f => univ.image (A f))
  have hb' := hb L hL
  dsimp at hb'
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _f : ↥F, L^a := sum_le_sum (fun i _ =>
          card_image_le.trans (by simpa using hr i))
      _ = F.card * L^a := by simp
      _ ≤ _ := (Nat.mul_le_mul_right _ hF.1).trans (by omega)
  · intro g hg
    obtain ⟨f,_,hg⟩ := mem_biUnion.mp hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact (hnp f i).mono (by omega)
  intro f hf q
  let t : ↥F := ⟨f,hf⟩
  obtain ⟨z,hz,hs⟩ := he t q
  change Span _ _ (alt fun w => t.val (slot w q))
  rw [hs]
  exact (of_matrix (hr t) (fun i => mem_biUnion.mpr
    ⟨t,mem_univ _,mem_image_of_mem _ (mem_univ i)⟩) q z hz).mono
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem close (e : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H : Type} [AddCommGroup H] {L : ℕ} {F : Finset (H → ℝ)},
      2 ≤ L → Dict e L F → ∃ J ⊇ F, Dict e (L^C) J ∧ Tower (L^C) e J := by
  induction e with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro H inst L F hL hF
    rw [pow_one]
    exact ⟨F,Subset.refl _,hF,.zero (fun f hf => (hF.2 _ hf).zero_const)⟩
  | succ e ih =>
    obtain ⟨a,ha,hl⟩ := lower e
    obtain ⟨b,hb,hc⟩ := ih
    obtain ⟨C,hC,hsize⟩ := ((Rate.self.add ((Rate.self.pow a).pow b)).add (.const (e+2)))
    refine ⟨C,hC,?_⟩
    intro H inst L F hL hF
    obtain ⟨D,hD,hs⟩ := hl hL hF
    obtain ⟨J,hJ,hj,ht⟩ := hc (hL.trans (le_pow ha)) hD
    have hsize' := hsize L hL
    dsimp at hsize'
    have hB : (L^a)^b ≤ L^C := by omega
    have hA := (le_pow hb).trans hB
    refine ⟨F ∪ J,subset_union_left,⟨?_,?_⟩,.next (ht.mono hB) subset_union_right ?_⟩
    · exact (card_union_le _ _).trans ((Nat.add_le_add hF.1 hj.1).trans (by omega))
    · intro f hf
      rcases mem_union.mp hf with hf|hf
      · exact (hF.2 f hf).mono (le_pow hC)
      · exact ((hj.2 f hf).degree (Nat.le_succ _)).mono hB
    intro f hf q
    rcases mem_union.mp hf with hf|hf
    · refine ((hs f hf q).mono (Nat.pow_le_pow_right (by decide) hA)).enlarge ?_
      exact image_mono _ (product_subset_product hJ (Subset.refl _))
    exact (low_alt q hf).mono (Nat.pow_le_pow_right (by decide) (by omega))

end Propagate

open Propagate in
theorem compression (e : ℕ) : Compression e := by
  obtain ⟨a,ha,hc⟩ := close e
  obtain ⟨C,hC,hsize⟩ := ((Rate.self.pow a).add (Rate.self.add
    (cost_rate e (Rate.self.pow a) ((Rate.const e).add Rate.self))))
  refine ⟨C,hC,?_⟩
  intro L hL H inst F hF
  obtain ⟨J,hj,hJ,ht⟩ := hc hL hF
  have hb := hsize L hL
  dsimp at hb
  refine ⟨J,hj,hJ.mono (by omega),?_⟩
  intro S U hu z hz
  exact (ht.compress hu (hz.weaken le_rfl le_rfl hj (Subset.refl _))).mono (by omega)

#print axioms compression

end Cyclic.Orders.Agreement
end
