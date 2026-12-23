import OrdersBracketNearFourAverage
import OrdersBracketNearFourCorrect
import OrdersBracketNearFourLattice

/-! Simultaneous word realization. One-dimensional translates produce
individual wraps. A single dense translate of the entire box supplies
a common multiplier and a short word in the residue group. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace ShortGrid

variable {I : Type} [NeZero p] {tag : ZMod p → I} {Y : ZMod p → Vec r}
  {χ : Fin r → ZMod p} {E : Finset (ZMod p)} {J M d : Fin r → ℕ}
  {β : Fin r → Vec r} {h : Fin r → ZMod p} {R : ℕ}

def Useful (n : ℕ) (χ : Fin r → ZMod p) (Y : ZMod p → Vec r)
    (tag : ZMod p → I) (E : Finset (ZMod p)) :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ v : Vec r, (x-y,v) ∈ graph χ → ‖v‖ ≤ eps n →
    AWord tag Y 1 v

theorem useful (hY : ∀ x, (x,Y x) ∈ graph χ) (hs : StableGrid n Y)
    (ht : (Cube.values tag).card ≤ 2^n) :
    ∃ E : Finset (ZMod p), Fintype.card (ZMod p) ≤ (2^n * 2^n) * E.card ∧
      Useful n χ Y tag E := by
  obtain ⟨S,hS,he⟩ := hs
  obtain ⟨E,hE,hb,hc⟩ := single_tag (pr_card hS) tag ht
  refine ⟨E,hb,fun x hx y hy v hv hn => ?_⟩
  exact AWord.edge (hc _ hx _ hy) (he _ (hE hx) _ (hE hy) v (realize (hY _) hv) hn)

theorem wrap {v : Vec r} {u : ZMod p} {N : ℕ}
    (hE : Fintype.card (ZMod p) ≤ B * E.card) (he : Useful n χ Y tag E)
    (hv : (u,v) ∈ graph χ) (hn : ((B*N:ℕ):ℝ) * ‖v‖ ≤ eps n) :
    ∃ d : ℕ, N ≤ d ∧ d ≤ B*N ∧ AWord tag Y 1 ((d:ℤ) • v) := by
  let f := fun i : Fin (B+1) => (i.val * N) • u
  obtain ⟨x,i,j,hij,hi,hj⟩ := two_hits hE f
  let c := (j.val-i.val)*N
  have hlt : i.val < j.val := hij
  have hl : N ≤ c := Nat.le_mul_of_pos_left _ (by omega)
  have hu : c ≤ B*N := Nat.mul_le_mul_right _ (by omega)
  refine ⟨c,hl,hu,?_⟩
  rw [natCast_zsmul]
  refine he _ hj _ hi _ ?_ (norm_nsmul_le.trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (norm_nonneg _)).trans hn))
  have hsub : x + f j - (x + f i) = c • u := by
    rw [add_sub_add_left_eq_sub]
    unfold f c
    rw [Nat.sub_mul,← natCast_zsmul,← natCast_zsmul,← natCast_zsmul,
      Nat.cast_sub (Nat.mul_le_mul_right _ hlt.le),sub_smul]
  rw [hsub]
  exact (graph χ).nsmul_mem hv c

omit [NeZero p] in
lemma combine_mem (hh : ∀ i, (h i, β i) ∈ graph χ) (z : Coeff r) :
    (combine h z, combine β z) ∈ graph χ := by
  have he : (combine h z, combine β z) = ∑ i, z i • (h i, β i) := by
    apply Prod.ext <;> simp [combine_apply,Prod.fst_sum,Prod.snd_sum]
  rw [he]
  exact (graph χ).sum_mem fun i _ => (graph χ).zsmul_mem (hh i) _

lemma norm_combine {z : Coeff r} {u : Fin r → ℕ}
    (hz : ∀ i, |z i| ≤ (u i:ℤ)) :
    ‖combine β z‖ ≤ ∑ i, (u i:ℝ) * ‖β i‖ := by
  rw [combine_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  apply (norm_zsmul_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Int.norm_eq_abs]
  exact_mod_cast hz i

theorem simultaneous (hE : Fintype.card (ZMod p) ≤ B * E.card)
    (he : Useful n χ Y tag E) (hh : ∀ i, (h i, β i) ∈ graph χ)
    (hJ : ∀ i, 1 ≤ J i) (hM : ∀ i, M i ≤ R * J i)
    (hn : (∑ i, ((B*J i:ℕ):ℝ) * ‖β i‖) ≤ eps n) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ B ∧ ∀ H : ℕ, ∀ z : Coeff r, (∀ i, |z i| ≤ (H:ℤ)*M i) →
      AWord tag Y (2*B+r*(B*H*R+2*B)) (q • combine β z) := by
  have h₁ (i : Fin r) : ((B*J i:ℕ):ℝ) * ‖β i‖ ≤ eps n :=
    (single_le_sum (f := fun i => ((B*J i:ℕ):ℝ) * ‖β i‖)
      (fun _ _ => by positivity) (mem_univ i)).trans hn
  choose d hdl hdu hw using fun i => wrap hE he (hh i) (h₁ i)
  let _ : ∀ i, NeZero (d i) := fun i => ⟨Nat.ne_of_gt ((hJ i).trans (hdl i))⟩
  obtain ⟨x,S,hS,hs⟩ := dense_translate hE (fun z : Box d => combine h (rep z))
  apply box_multiple S hS _ hw (fun i => (hM i).trans (Nat.mul_le_mul_left _ (hdl i)))
  intro y hy z hz
  apply he _ (hs _ hy) _ (hs _ hz)
  · rw [add_sub_add_left_eq_sub,← map_sub]
    exact combine_mem hh _
  · exact (norm_combine (u := fun i => B*J i) (fun i =>
      (rep_sub y z i).trans (Nat.cast_le.mpr (hdu i)))).trans hn

#print axioms useful
#print axioms wrap
#print axioms simultaneous
end ShortGrid
end Cyclic.Orders.NearFour
end
