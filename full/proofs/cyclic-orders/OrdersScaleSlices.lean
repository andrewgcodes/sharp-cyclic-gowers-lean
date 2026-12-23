import OrdersScaleSamples

/-! Scale changes do not cost a thin row. First give each
retained row a common lower degree bound, then lift the chosen
row set back to actual pairs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
variable {H : Type} [Fintype H] [Nonempty H] {P : H × H → Prop}

def rich (P : H × H → Prop) (n : ℕ) (s : H) := eps n ≤ pr (fun t => P (s,t))
def keep (P : H × H → Prop) (n : ℕ) (z : H × H) := P z ∧ rich P n z.1

lemma cutoff (hp : eps n ≤ pr P) : eps (n+1) ≤ pr (keep P (n+1)) := by
  let f := fun s t => P (s,t)
  have hh := Catalogue.prune f (eps (n+1)) (eps_pos _).le
  rw [← Cube.pr_equiv (Equiv.prodComm H H) P] at hp
  rw [← Cube.pr_equiv (Equiv.prodComm H H) (keep P (n+1))]
  have he : eps (n+1)+eps (n+1) = eps n := by
    unfold eps
    rw [pow_succ]
    field_simp
    ring
  have hm := le_trans (le_sub_iff_add_le.mpr (he.le.trans hp)) hh
  exact hm.trans (Cube.pr_mono fun _ h => ⟨h.2,h.1⟩)

theorem recover {T : H → Prop} (ht : ∀ s, T s → rich P n s) (hp : eps m ≤ pr T) :
    eps (m+n) ≤ pr (fun z : H × H => P z ∧ T z.1) := by
  have h := Cube.pr_partial T (fun s t => P (s,t) ∧ T s) (b:=eps n)
    (fun s hs => (ht s hs).trans (Cube.pr_mono fun t he => ⟨he,hs⟩))
  exact (show eps (m+n) = eps m * eps n by rw [eps,eps,eps,pow_add,div_mul_div_comm,one_mul]).le.trans
    ((mul_le_mul_of_nonneg_right hp (eps_pos _).le).trans h)

#print axioms recover
end Cyclic.Orders.Joint.Scale
end
