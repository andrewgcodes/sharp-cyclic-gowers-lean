import OrdersWindowTrim

/-! Discard labels whose empirical mass is more than
eight over the input density times their original mass. The remaining
samples carry at least half of the prescribed density in expectation. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



variable {π : Z → I → X}

theorem Trial.choose (h : Trial π r) (hr : 0 ≤ r) (hc : size V * r ≤ 3)
    (D : X → Prop) (f : X → V) (hp : eps n ≤ pr D) :
    ∃ z, eps (n+1) ≤ pr (kept π (2^(n+3)) D f z) := by
  let B : ℝ := 2^(n+3)
  let K := fun z => pr (kept π B D f z)
  let L := fun z => ∑ v, overload π B (fibre D f v) z
  let μ := Law.unif Z
  have hc' : B * μ.avg L ≤ 4 :=
    (h.trim hr B D f).trans (by linarith [(pr_range D).2])
  have hL : μ.avg L ≤ eps (n+1) := by
    apply le_of_mul_le_mul_left _ (show 0 < B by unfold B; positivity)
    exact hc'.trans_eq (by unfold B eps;rw [pow_add,pow_add];field_simp;ring)
  have hK : μ.avg K + μ.avg L = pr D := by
    rw [← Law.avg_add,← h.mean D]
    exact μ.avg_congr (fun z _ => accounting π B D f z)
  obtain ⟨z,_,hz⟩ := exists_max_image univ K univ_nonempty
  refine ⟨z,le_trans ?_ (μ.avg_of_le (f:=K) fun j _ => hz j (mem_univ _))⟩
  have he : eps (n+1) + eps (n+1) = eps n := by
    unfold eps
    rw [pow_succ]
    field_simp
    ring
  linarith only [hL,hK,hp,he]

#print axioms Trial.choose
end Cyclic.Orders.Joint.Window
end
