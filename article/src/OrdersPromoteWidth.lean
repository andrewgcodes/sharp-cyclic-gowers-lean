import OrdersPromoteSpan
import OrdersLayersStrip

/-! Correct one weight at a time. The number of new letters is bounded
uniformly, even when the horizontal dimension is arbitrarily large. -/
noncomputable section
namespace Cyclic.Orders.Nil.Promote
open Finset Sharp.Vertical Module
open Model (face Cube Changes)
open scoped Classical
set_option autoImplicit false
variable {d i j B a : ℕ} {G H : Model d} {π : G.Hom H} {δ : ℝ}

def price (G : Model d) (δ : ℝ) :=
  (finrank ℚ (G.layerQ 2) : ℝ) * (4^(2*G.step) * δ)

def width (G : Model d) (a : ℕ) (δ : ℝ) :=
  (2:ℝ)^a * (((2*G.step+1:ℕ) : ℝ) * price G δ)

lemma price_nonneg (G : Model d) (hδ : 0 ≤ δ) : 0 ≤ price G δ := by
  unfold price
  positivity

variable (h : Upgrade G H j B π)
include h

theorem Upgrade.correct (hj : 3 ≤ j) (hδ : 0 ≤ δ) (hb : Basic G a j B δ)
    (s : Vertex a) (hi : 2 ≤ i) (hs : s.card ≤ i)
    (x : Vec d) (hx : H.level i (π.toFun x)) :
    G.Changes (face s ∅ x) (((H.step+1-i:ℕ):ℝ) * price G δ) := by
  have hp := price_nonneg G hδ
  generalize he : H.step+1-i = l
  induction l generalizing i x with
  | zero =>
    have hz := H.level_end (H.level_mono (by omega) hx)
    have hz' : x = 0 := h.bij.1 (hz.trans π.zero.symm)
    rw [hz',show face s ∅ (0 : Vec d) = fun _ => 0 by funext; simp [face]]
    exact Changes_zero G a (by positivity)
  | succ l ih =>
    have hl : i ≤ H.step := by omega
    have hh := h.realize_span hj hδ hb s hi hs ((h.level i x).mp hx)
    rw [π.logQ_map h.cont] at hh
    obtain ⟨y,hy,hc⟩ := hh
    have hc' : G.Changes (face s ∅ y) (price G δ) := by
      apply hc.mono
      unfold price
      rw [← h.step]
      gcongr; norm_num
    let z := G.mul (G.inv y) x
    have hz : H.level (i+1) (π.toFun z) := by
      rw [show z = _ from rfl,π.mul,π.inv]
      exact hy.remove hx (by omega)
    have hr := ih (i := i+1) (by omega) (by omega) z hz (by omega)
    have heq : (fun u => G.mul (face s ∅ y u) (face s ∅ z u)) = face s ∅ x := by
      funext u
      by_cases hu : s ⊆ u <;> simp [face,hu,z]
    have hg := hc'.mul hr
    rw [heq,add_comm] at hg
    rw [Nat.cast_succ,add_mul,one_mul]
    exact hg

theorem Upgrade.upper_bound (hj : 3 ≤ j) (hδ : 0 ≤ δ) (hb : Basic G a j B δ)
    (s : Vertex a) (x : Vec d) (hx : H.level s.card (π.toFun x)) :
    G.Changes (face s ∅ x) (((2*G.step+1:ℕ):ℝ) * price G δ) := by
  have hp := price_nonneg G hδ
  by_cases hi : 2 ≤ s.card
  · apply (h.correct hj hδ hb s hi le_rfl x hx).mono
    rw [h.step]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hp
  rw [h.level,low_eq G hj B (by omega),G.log_mem_layerQ] at hx
  exact (Cube.basic s ∅ (by simp) (G.level_mono (by simp) hx)).changes.mono (by positivity)

theorem Upgrade.cubes (hj : 3 ≤ j) (hδ : 0 ≤ δ) (hb : Basic G a j B δ)
    (c : Vertex a → Vec d) (hc : H.Cube c) :
    ∃ b : Vertex a → Vec d, (∀ w, π.toFun (b w) = c w) ∧ G.Changes b (width G a δ) := by
  have hp := price_nonneg G hδ
  let P (c : Vertex a → Vec d) (r : ℝ) :=
    ∃ b : Vertex a → Vec d, (∀ w, π.toFun (b w) = c w) ∧ G.Changes b r
  refine Cube.bounded_faces H P ⟨_,fun _ => π.zero,Changes_zero G a le_rfl⟩ ?_ ?_
    (((2*G.step+1:ℕ) : ℝ) * price G δ) (by positivity) ?_ c hc
  · rintro c b u v ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    exact ⟨_,fun w => by rw [π.mul,hx,hy],hx'.mul hy'⟩
  · rintro c u v ⟨x,hx,hx'⟩ hh
    exact ⟨x,hx,hx'.mono hh⟩
  intro s y hy
  obtain ⟨x,rfl⟩ := h.bij.2 y
  refine ⟨face s ∅ x,fun w => ?_,h.upper_bound hj hδ hb s x hy⟩
  simp only [face,apply_ite π.toFun,π.zero]

#print axioms Upgrade.correct
#print axioms Upgrade.cubes
end Cyclic.Orders.Nil.Promote
end
