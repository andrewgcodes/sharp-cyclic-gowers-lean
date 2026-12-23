import OrdersCrossingRecenter

/-! Choose all parameters after averaging over the original
derivative directions. The new test retains signed correlation
on the entire product, with a single numerical choice of seeds. -/
noncomputable section
namespace Cyclic.Orders.Joint.Crossing
open Finset Gowers
open Arity (clockDiff)
open scoped Classical ComplexConjugate BigOperators
set_option autoImplicit false
variable {p : ℕ} [Fact (Nat.Prime p)] (f : ZMod p → ℂ)
variable {T : ℕ}
variable {ε α : ℝ}
open Cyclic.Orders.NearFour.Sweep (Seed site variance)
variable {I : Type} [Fintype I]
variable {δ : ℝ} {B : ℕ}
variable {N : ℕ}
variable {A : I → ZMod p → ZMod p → ℂ} {c : ZMod p → I → ℂ}
open Cyclic.Orders.Flag (X der avg der_bound)
variable {r : ℕ} {η : ℝ}


def updateTest (A : X p r → I → ZMod p → ZMod p → ℂ) (c : X p r → ZMod p → I → ℂ)
    (T N B : ℕ) (d : Draw p) (q : ZMod p) (v : X p (r+2)) :=
  let h := Fin.tail (Fin.tail v)
  recenter (regressed (A h) (c h) T N B d) q (v 0) (Fin.tail v 0)

lemma update_rows (A : X p r → I → ZMod p → ZMod p → ℂ) (c : X p r → ZMod p → I → ℂ)
    (T N B : ℕ) (d : Draw p) (q : ZMod p) (h : X p r) :
    twoRows (updateTest A c T N B d q) h = recenter (regressed (A h) (c h) T N B d) q := by
  funext t y
  simp only [twoRows,updateTest,Fin.cons_zero,Fin.tail_cons]

set_option maxHeartbeats 1000000 in
theorem original_update [Nonempty I] [NeZero T] [NeZero N]
    (ht : Tuning p (Fintype.card (I × I)) T N B (η^8/2) δ ε)
    (hf : Bdd f) {V : X p (r+2) → ℂ} (hv : Bdd V)
    (A : X p r → I → ZMod p → ZMod p → ℂ) (c : X p r → ZMod p → I → ℂ)
    (ha : ∀ h i x, Bdd (A h i x)) (hc : ∀ h y, budget (c h y))
    (he : ∀ h, twoRows V h = blend (A h) (c h))
    (hη : 0 ≤ η) (hs : η ≤ (𝔼 v, avg f v * conj (V v)).re) :
    ∃ d q, η^16/2 * seedGain T δ ≤
      (𝔼 v, avg f v * conj (updateTest A c T N B d q v)).re := by
  have hm := mul_le_mul_of_nonneg_right (original_hits f hf V hv hη hs) (seedGain_nonneg T δ)
  rw [expect_mul] at hm
  simp only [he] at hm
  have hp := hm.trans (expect_le_expect (s:=univ) (fun h _ =>
    integrated_gain (der f h) ht (ha h) (hc h)))
  rw [expect_comm] at hp
  obtain ⟨d,_,hd⟩ := exists_le_of_le_expect univ_nonempty hp
  simp only [← recenter_score] at hd
  rw [expect_comm] at hd
  obtain ⟨q,_,hq⟩ := exists_le_of_le_expect univ_nonempty hd
  refine ⟨d,q,?_⟩
  rw [two_row_mean,Complex.re_expect]
  simpa only [update_rows] using hq

#print axioms update_rows
#print axioms original_update

end Cyclic.Orders.Joint.Crossing
end
