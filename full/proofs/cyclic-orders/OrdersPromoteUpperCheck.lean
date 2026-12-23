import OrdersPromoteUpper

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Moments Cube
open scoped Classical
set_option autoImplicit false
variable {k j D : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
  {η : ℝ} {B : Balls V} {a : Word k → Params k H → V} {R : Params (k-j) H → V}

lemma UpperResult.simultaneous (h : UpperResult B D a j η R) (hη : 0 ≤ η) :
    pr (fun c => ¬∀ u : Word k, ∀ hu : u.card = j,
      B.near D (a u c - sign u • R (upperProj u hu c))) ≤ volume k * η := by
  let P := fun u : Word k => fun c => ¬∀ hu : u.card = j,
    B.near D (a u c - sign u • R (upperProj u hu c))
  have hp (u) : pr (P u) ≤ η := by
    by_cases hu : u.card = j
    · refine (pr_mono ?_).trans (h.compare u hu)
      exact fun _ hn he => hn (fun _ => he)
    simpa [P,hu,Gowers.pr_expect] using hη
  rw [← size_word]
  apply le_trans _ (pr_union_bound hp)
  apply pr_mono
  intro c hc
  by_contra! h'
  exact hc h'

#print UpperResult
#check pr_upperProj
#check face_upperProj
#check Upper.extract
#check upper_cochain
#check UpperResult.simultaneous
#print axioms UpperResult.simultaneous
#print axioms pr_upperProj
#print axioms face_upperProj
#print axioms Upper.extract
#print axioms upper_cochain
end Cyclic.Orders.Agreement
end
