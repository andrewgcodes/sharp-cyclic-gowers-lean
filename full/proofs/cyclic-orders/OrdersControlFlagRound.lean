import OrdersControlFlagSupport

/-! Round a real polynomial once. The coboundary of the integral part
uses only coefficients indexed by lower-degree monomials. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Nil Nil.Bin
open Sharp (eps)
open NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Mask
open Agreement.Multi (flat)
variable {m r d : ℕ}

open Quant (Coeff Whole act read)

lemma form_prod (σ : Fin d → Fin m) (s : Finset (Fin d)) :
    Form (flat m r) s.card (fun x => ∏ i ∈ s, x (σ i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_comm]
    simp only [prod_insert hi]
    exact ih.var _

lemma diag (P : MultilinearMap ℝ (fun _ : Fin (r+1) => Vec m) ℝ) :
    Form (flat m r) (r+1) (fun x => P (fun _ => x)) := by
  let v := fun j : Fin m => (Pi.single j (1:ℝ) : Vec m)
  have e (x : Vec m) : ∑ j, x j • v j = x := by
    funext i; simp [v,Finset.sum_apply,Pi.single_apply,mul_ite]
  let a := fun σ : Fin (r+1) → Fin m => P (fun i => v (σ i))
  have he (x : Vec m) : P (fun _ => x) =
      ∑ σ : Fin (r+1) → Fin m, a σ * ∏ i, x (σ i) := by
    have hm := P.map_sum (α := fun _ => Fin m) (fun _ j => x j • v j)
    simp only [e] at hm
    rw [hm]
    refine sum_congr rfl fun σ _ => ?_
    rw [P.map_smul_univ (fun i => x (σ i)) (fun i => v (σ i)),smul_eq_mul,mul_comm]
  simp only [he]
  apply (Quant.grading (flat m r)).sum (f := fun σ x => a σ * ∏ i, x (σ i))
  intro σ _
  simpa only [card_univ,Fintype.card_fin] using! (form_prod (r := r) σ univ).scale (a σ)

lemma rounding {C : Vec m → ℝ} (hc : Form (flat m r) (r+1) C) :
    ∃ J E : Coeff (flat m r), Whole (flat m r) J ∧ (∀ a, |E a| ≤ 1) ∧
      ∀ x, C x = read (flat m r) E x + read (flat m r) J x := by
  obtain ⟨a,ha,_⟩ := expansion hc le_rfl
  let J : Coeff (flat m r) := fun i => (⌊a i⌋:ℝ)
  refine ⟨J,a-J,fun i => ⟨_,rfl⟩,fun i => ?_,fun x => ?_⟩
  · change |Int.fract (a i)| ≤ 1
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  rw [Quant.read_sub,sub_add_cancel]
  exact ha x

def delta (J : Coeff (flat m r)) (t : Vec m) := J - act (flat m r) t J

lemma delta_small (J : Coeff (flat m r)) (t : Vec m) :
    Quant.Small (flat m r) (delta J t) := by
  intro a h
  rw [delta,Pi.sub_apply,Quant.act_top _ _ _ _ h,sub_self]

lemma delta_degree (J : Coeff (flat m r)) {z : ℤ → Vec m} (hz : (flat m r).Curve z)
    (a : Label r m) :
    curveGrading.deg (r+1-grade (flat m r) a.val) (fun i => delta J (z i) a.val) := by
  simp only [delta,Pi.sub_apply,Quant.act_apply]
  apply curveGrading.sub (curveGrading.const _)
  apply curveGrading.sum (f := fun b i => rho (flat m r) (z i) a.val b * J b)
  intro b _
  have hr := (rho_word (flat m r) a.val b).grading curveGrading (x := z) (y := z) hz hz
  have hb : grade (flat m r) b ≤ r+1 := b.property
  simpa only [mul_comm (J b)] using curveGrading.scale (J b)
    (curveGrading.mono (Nat.sub_le_sub_right hb (grade (flat m r) a.val)) hr)

lemma delta_eq (J : Coeff (flat m r)) (hJ : Whole (flat m r) J)
    {t x : Vec m} (hx : integral (x+t)) :
    ∃ n : ℤ, read (flat m r) J x = (n:ℝ) +
      ∑ a : Label r m, delta J t a.val * mon a.val.val x := by
  obtain ⟨n,hn⟩ := Quant.read_whole (flat m r) hJ hx
  have he : read (flat m r) (delta J t) x =
      ∑ a : Label r m, delta J t a.val * mon a.val.val x := by
    unfold Quant.read
    let s := univ.filter fun a => grade (flat m r) a < (flat m r).step
    rw [← Finset.sum_subtype s (p := fun a => grade (flat m r) a < (flat m r).step)
      (fun a => by simp [s]) (fun a => delta J t a * mon a.val x)]
    exact (sum_subset (subset_univ _) (fun i _ hi => by
      rw [delta_small J t i (by simpa [s] using hi),zero_mul])).symm
  refine ⟨n,?_⟩
  rw [← he,delta,Quant.read_sub,Quant.read_act]
  change _ = _ + (_ - read (flat m r) J (x+t))
  rw [hn,add_sub_cancel]

#print axioms diag
#print axioms delta_eq
end Mask
end Cyclic.Orders.Flag
end
