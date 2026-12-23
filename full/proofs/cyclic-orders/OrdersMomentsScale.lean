import OrdersMomentsTensor
import Mathlib.Data.Int.NatAbs

/-! Mixed tests from the elementary linear forms. This is the exact
coefficient bridge into the input of the lower-order induction. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
variable {e n L M : ℕ} {I H : Type} [Fintype I] [DecidableEq I] [AddCommGroup H]
  {F D : Finset (H → ℝ)}

lemma coeff_span {p : I → ℤ} (hp : Span (axes I) n p) (i : I) : (p i).natAbs ≤ n := by
  induction hp with
  | zero => simp
  | atom ha =>
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    by_cases h : i = j <;> simp [dir,h]
  | add _ _ ih ig => exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih ig)
  | neg _ ih => simpa using ih
  | mono _ hm ih => exact ih.trans hm

lemma symbol_le {p : I → ℤ} (hp : Span (axes I) n p) (t : Fin e → I) :
    (symbol p t).natAbs ≤ n^e := by
  unfold symbol tensor
  change Int.natAbsHom (∏ j, p (t j)) ≤ _
  rw [map_prod]
  change (∏ j, (p (t j)).natAbs) ≤ _
  exact (prod_le_prod (by intros; exact Nat.zero_le _) (fun i _ => coeff_span hp (t i))).trans_eq
    (by simp)

def scaled (z : Fin e → ℤ) (j : Fin e) := z j • dir j

lemma scaled_interp (z : Fin e → ℤ) (B : (Fin e → Fin e) → ℝ) :
    interpolate B (scaled z) = (∏ i, z i) • B id := by
  rw [interpolate,sum_eq_single_of_mem id (mem_univ id)]
  · simp [scaled,tensor,dir]
  · intro r _ hr
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hr
    have he : tensor (scaled z) r = 0 := by
      apply prod_eq_zero (mem_univ j)
      simp [scaled,dir,show r j ≠ j from hj]
    rw [he,zero_smul]

lemma Controls.scale {f : H → ℝ} (hc : Controls e L M F D) (hf : f ∈ F)
    {S : Finset H} {h : Fin e → H} (hh : ∀ i, Span S 1 (h i))
    (hn : 1 ≤ n) (hL : (e+1)*n ≤ 2^L) {z : Fin e → ℤ} (hz : ∀ j, (z j).natAbs ≤ n) :
    N (e-1) (extensionSize n e + M) D S
      (pol f (fun i => z i • h i) - (∏ i, z i) • pol f h) := by
  have hu (i) : Span (axes (Fin e)) n (scaled z i) :=
    ((Span.atom (mem_image_of_mem dir (mem_univ i))).zsmul (z i)).mono
      (by simpa using hz i)
  have hgap := hc.expansion hf hh hn hL hu
  rw [gap,scaled_interp] at hgap
  have hev (i) : lin (scaled z i) h = z i • h i := by
    change readLin h (z i • dir i) = _
    rw [map_zsmul]
    exact congrArg _ (lin_dir i h)
  simp only [hev,Function.comp_id] at hgap
  exact hgap

def inject (t : Fin e → I) (h : Fin e → H) : Fin e → I → H :=
  fun j i => if i = t j then h j else 0

lemma test_pull (f : H → ℝ) (p : I → ℤ) (t : Fin e → I) (h : Fin e → H) :
    Propagate.delta (fun x => f (lin p x)) (inject t h) 0 =
      pol f (fun j => p (t j) • h j) := by
  change Propagate.delta (f ∘ mapLin p) (inject t h) 0 = _
  rw [delta_linear,map_zero]
  have he : mapLin p ∘ inject t h = fun j => p (t j) • h j := by
    ext j
    change lin p (inject t h j) = _
    simp [lin,inject,smul_ite]
  rw [he]
  rfl

omit [Fintype I] in
lemma inject_bound (t : Fin e → I) (h : Fin e → H) (u : Word e) (i : I) (x : H) :
    Span (points (h,x)) e (slot u (inject t h,0) i) := by
  have ht (j) : Span (points (h,x)) 1 (inject t h j i) := by
    unfold inject
    split
    · exact .atom (mem_points_step _ _)
    · exact .nil
  simp only [Moments.slot_eq,Pi.add_apply,Pi.zero_apply,zero_add,Finset.sum_apply]
  simpa using subsum_span ht u

end Reduce
#print axioms Reduce.Controls.scale
#print axioms Reduce.test_pull
end Cyclic.Orders.Agreement
end
