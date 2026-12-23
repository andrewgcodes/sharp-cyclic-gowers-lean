import OrdersGowersNearFourPriority
import OrdersOrderedMass
import U3Partners
import GowersOrthogonality

/-! On a popular set the predicted label is constant on all close
pairs. The closeness test sees only the predictor frequencies. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Priority
open Finset U3.Predict Sharp Gowers
open Cube (pr len)
open scoped Classical BigOperators
set_option autoImplicit false
variable {V : Type} [DecidableEq V] {p b d : ℕ} [NeZero p]
  {f : ZMod p → V} {γ : Fin d → ZMod p} {ν : ZMod p → V → ℝ}

lemma dyadic_half (m : ℕ) : eps (m+1) = eps m / 2 := by rw [eps,eps,pow_succ,div_div]

lemma density (m : ℕ) (E : Finset (ZMod p)) :
    eps m ≤ pr (fun x => x ∈ E) ↔ eps m * (p:ℝ) ≤ len E := by
  rw [Cube.le_pr]
  simp [Counting.num,Counting.size,len,ZMod.card]

lemma heavy (h : Good b univ f γ ν) :
    eps (b+1) ≤ pr (fun x => eps (b+1) ≤ ν x (f x)) := by
  obtain ⟨hn,hs,hp,_⟩ := h
  simp only [mem_univ,if_true] at hp
  have hle (x) : ν x (f x) ≤ 1 :=
    (single_le_sum (f := ν x) (fun _ _ => hn _ _) (mem_image_of_mem f (mem_univ x))).trans_eq (hs x)
  have hhi : (𝔼 x, ν x (f x)) ≤
      pr (fun x => eps (b+1) ≤ ν x (f x)) + eps (b+1) := by
    rw [pr_expect]
    conv_rhs =>
      rhs
      rw [← Fintype.expect_const (ι := ZMod p) (eps (b+1))]
    rw [← expect_add_distrib]
    apply expect_le_expect
    intro x _
    split
    · exact (hle x).trans (le_add_of_nonneg_right (eps_pos _).le)
    · rename_i hx
      exact (not_le.mp hx).le.trans (le_add_of_nonneg_left le_rfl)
  change eps b ≤ _ at hp
  linarith only [hp,hhi,dyadic_half b]

theorem capture (h : Good b univ f γ ν) :
    ∃ S : Finset (ZMod p), eps ((b+2)+(b+1)) ≤ pr (· ∈ S) ∧
      ∀ x ∈ S, ∀ y ∈ S, (∀ i, ‖chi (γ i) x - chi (γ i) y‖ ≤ eps (2*b+2)) → f x = f y := by
  let D := univ.filter (fun x => eps (b+1) ≤ ν x (f x))
  have hd : eps (b+1) ≤ pr (· ∈ D) := by simpa [D] using heavy h
  have hh (x) (hx : x ∈ D) : eps (b+2) ≤ ν x (f x) :=
    (eps_le (Nat.le_succ _)).trans (mem_filter.mp hx).2
  have hs (x) : ∑ v ∈ D.image f, ν x v ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (image_mono f (subset_univ D))
      (fun _ _ _ => h.1 _ _)).trans_eq (h.2.1 x)
  obtain ⟨S,hS,hcard,hgood⟩ := thin f ν D h.1 hs hh
  refine ⟨S,(density _ _).mpr ?_,?_⟩
  · rw [Ordered.eps_add',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((density _ _).mp hd) (eps_pos _).le).trans hcard
  have hstab (x y) (hy : y ∈ S)
      (he : ∀ i, ‖chi (γ i) x - chi (γ i) y‖ ≤ eps (2*b+2)) :
      eps (b+2) ≤ ν x (f y) := by
    have hv := h.2.2.2 x y _ (eps_pos _).le he
    have ht := (single_le_sum (f := fun v => |ν x v - ν y v|)
      (fun v _ => abs_nonneg _) (mem_image_of_mem f (mem_univ y))).trans hv
    have heq : (2:ℝ)^b * eps (2*b+2) = eps (b+2) := by
      rw [show 2*b+2 = b+(b+2) by omega,eps,eps,pow_add]
      field_simp
    rw [heq] at ht
    have hn : eps (b+1) ≤ ν y (f y) := (mem_filter.mp (hS hy)).2
    linarith only [hn,(abs_le.mp ht).1,dyadic_half (b+1)]
  intro x hx y hy he
  exact hgood x hx y hy (hstab x y hy he)
    (hstab y x hx (fun i => by rw [norm_sub_rev]; exact he i))

#print axioms capture
end Cyclic.Orders.NearFour.Priority
end
