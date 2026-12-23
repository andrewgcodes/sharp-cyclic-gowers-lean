import OrdersHistoricalDegree

/-! Freeze one reference at a time. Squaring the retained
density in each of the three directions gives all eight true
incidences, each with its three historical degree bounds. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] [Fintype H] {n : ℕ}

theorem reference (E : Point H → Prop) (e : ((H × H) × H) ≃ Point H) (he : eps n ≤ pr E) :
    ∃ a, eps (n*2) ≤ pr (fun z => E z ∧ E (e ((e.symm z).1,a))) := by
  let D := fun y a => E (e (y,a))
  have hd : eps n ≤ (Law.unif (H × H)).avg fun y => pr (D y) :=
    he.trans_eq ((Ordered.pr_bij e E).symm.trans (Cube.pr_pair D))
  have hh := (pow_le_pow_left₀ (eps_pos _).le hd 2).trans ((Law.unif (H × H)).avg_sq _)
  rw [← eps_pow] at hh
  simp_rw [← pr_product] at hh
  have H' : eps (n*2) ≤ pr (fun z : (H × H) × H × H => D z.1 z.2.1 ∧ D z.1 z.2.2) :=
    hh.trans_eq (Cube.pr_pair (fun y (t : H × H) => D y t.1 ∧ D y t.2)).symm
  rw [← Ordered.pr_bij (Equiv.prodAssoc (H × H) H H)] at H'
  let P := fun (z : (H × H) × H) a => D z.1 z.2 ∧ D z.1 a
  change _ ≤ pr (fun z : ((H × H) × H) × H => P z.1 z.2) at H'
  rw [Cube.pr_pair_rev P] at H'
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => pr (fun z => P z a)) univ_nonempty
  refine ⟨a,?_⟩
  rw [← Ordered.pr_bij e]
  simp only [Equiv.symm_apply_apply]
  exact H'.trans (Law.avg_of_le _ (fun i _ => ha i (mem_univ _)))

def Cross (P : Point H → Prop) (a b c : H) (z : Point H) :=
  ((P z ∧ P (a,z.2.1,z.2.2)) ∧ (P (z.1,b,z.2.2) ∧ P (a,b,z.2.2))) ∧
  ((P (z.1,z.2.1,c) ∧ P (a,z.2.1,c)) ∧ (P (z.1,b,c) ∧ P (a,b,c)))

theorem historical (E : Point H → Prop) (he : eps n ≤ pr E) :
    ∃ a b c, eps ((n+1)*8) ≤ pr (Cross (fun z => E z ∧ DenseAt (n+3) E z) a b c) := by
  let D := fun z => E z ∧ DenseAt (n+3) E z
  obtain ⟨a,h₁⟩ := reference D (first H) (degree E he)
  obtain ⟨b,h₂⟩ := reference _ (second H) h₁
  obtain ⟨c,h₃⟩ := reference _ (third H) h₂
  rw [show (n+1)*2*2*2 = (n+1)*8 by ring] at h₃
  exact ⟨a,b,c,h₃⟩

#print axioms reference
#print axioms historical
end Cyclic.Orders.Joint.Response
end
