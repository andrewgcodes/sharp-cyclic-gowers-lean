import OrdersPartnersBalanceLabels
import OrdersCoordLeadBasic

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false

variable {d p : ℕ} {G : Model d}

namespace Rarity
open Pair
open Sharp.Balance (Word)

lemma coord_collect (R : Raw d) (k : ℕ) :
    R.WMap R.w (fun x _ => R.collect x k) := by
  induction k with
  | zero => exact .zero
  | succ n ih =>
    by_cases hn : n < d
    · simp only [Raw.collect,dif_pos hn]
      exact ih.prod (Raw.WMap.fst.single _)
    simpa only [Raw.collect,dif_neg hn] using ih

/-- Leading evaluation is independent of collection in ordered coordinates
when the raw mixed correction has degree below the tested degree. -/
lemma correction_word (R : Raw d) (l : Z d) {k : ℕ}
    (h : Cross R.w k (fun x y => pairing l (R.mul x y) - (pairing l x + pairing l y))) :
    Word R.w k (fun x _ => pairing l (R.encode x) - pairing l x) := by
  suffices ∀ n ≤ d, Word R.w k (fun x _ =>
      pairing l (R.collect x n) - pairing l (cut x n)) by
    simpa only [Raw.encode,cut_full] using this d le_rfl
  intro n hn
  induction n with
  | zero =>
    simp only [Raw.collect,cut_zero,sub_self]
    exact Word.zero
  | succ n ih =>
    let i : Fin d := ⟨n,hn⟩
    have he := Raw.WMap.cross h (coord_collect R n) (Raw.WMap.fst.single i)
    convert he.add (ih (by omega)) using 1
    funext x y
    rw [Raw.collect,dif_pos (show n < d from hn)]
    have hcut : cut x (n+1) = cut x n + axis i (x i) := Raw.cut_next x i
    rw [hcut,map_add]
    dsimp only [i]
    ring

lemma encode_lead (R : Raw d) (l : Z d) (k : ℕ) (hk : 1 ≤ k)
    (h : Cross R.w (k-1) (fun x y => pairing l (R.mul x y) - (pairing l x + pairing l y)))
    (g : ℤ → Vec d) (hg : R.model.Curve g) :
    pairing l (lead k (fun n => R.encode (g n))) = pairing l (lead k g) := by
  have hp := (correction_word R l h).grading curveGrading (x := g) (y := g) hg hg
  rw [pairing_lead,pairing_lead,← sub_eq_zero,← sLead_sub]
  exact sLead_zero_of_lt hp (by omega)

variable (L : Test (H G))

lemma raw_reduced
    (h₁ : Cross G.w (L.k-1) (fun x y => pairing (base L) (G.mul x y) -
      (pairing (base L) x + pairing (base L) y)))
    (h₂ : Cross G.w L.k (fun x y => pairing (side L) (G.mul x y) -
      (pairing (side L) x + pairing (side L) y))) :
    Cross (raw G).w (L.k-1) (fun x y => pairing L.l ((raw G).mul x y) -
      (pairing L.l x + pairing L.l y)) := by
  change Cross (Pair.weight G) (L.k-1) (fun x y => pairing L.l (op G x y) - (pairing L.l x + pairing L.l y))
  convert (cross_left G h₁).add (cross_diff G h₂) using 1
  funext x y
  simp only [raw_pairing,fst_op,snd_op,map_sub]
  ring

lemma label_lead (g : ℤ → Vec (dim G))
    (he : pairing L.l (lead L.k (fun n => (raw G).encode (g n))) =
      pairing L.l (lead L.k g)) :
    L.value g = pairing (base L) (lead L.k (fun n => (left G).toFun (g n))) +
      pairing (side L) (lead L.k (fun n => (right G).toFun (g n) - (left G).toFun (g n))) := by
  rw [Test.value,← he,pairing_lead,pairing_lead,pairing_lead]
  simp only [raw_pairing,sLead_add]
  rfl

lemma label_lead_one (g : ℤ → Vec (dim G)) (hk : L.k = 1) :
    L.value g = pairing (base L) (lead L.k (fun n => (left G).toFun (g n))) +
      pairing (side L) (lead L.k (fun n => (right G).toFun (g n) - (left G).toFun (g n))) := by
  apply label_lead
  rw [pairing_lead,pairing_lead]
  have he (n) := on_level L (x := g n) (by rw [hk]; exact (H G).level_one _)
  simp only [he,raw_pairing]
  rfl

#print axioms encode_lead
#print axioms raw_reduced
#print axioms label_lead_one
end Rarity

end Cyclic.Orders.Nil.Balance
end
