import OrdersProbeImage

/-! The first reference comes from the box inequality. The
second is chosen after excluding rare differences. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n l : ℕ} [NeZero p] {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
open Cyclic.Orders.Joint.Response (Point)
variable {H : Type} [AddCommGroup H] [Fintype H]

theorem one (E : Point H → Prop) (e : (H × H) × H ≃ Point H)
    (he : eps n ≤ pr E) (good : H → Prop)
    (hg : pr (fun a => ¬ good a) ≤ eps (n*2+1)) :
    ∃ a, good a ∧ eps (n*2+1) ≤ pr (fun z => E z ∧ E (e ((e.symm z).1,a))) := by
  let A := fun y a => E (e (y,a))
  have hd : eps n ≤ (Law.unif (H × H)).avg fun y => pr (A y) :=
    he.trans_eq ((Ordered.pr_bij e E).symm.trans (Cube.pr_pair A))
  have hh := (pow_le_pow_left₀ (eps_pos _).le hd 2).trans
    ((Law.unif (H × H)).avg_sq (fun y => pr (A y)))
  rw [← eps_pow] at hh
  simp_rw [← Response.pr_product] at hh
  let P := fun (z : (H × H) × H) a => A z.1 z.2 ∧ A z.1 a
  have h₀ : eps (n*2) ≤ pr (fun z : ((H × H) × H) × H => P z.1 z.2) :=
    hh.trans_eq ((Cube.pr_pair (fun y (t : H × H) => A y t.1 ∧ A y t.2)).symm.trans
      (Ordered.pr_bij (Equiv.prodAssoc (H × H) H H) _).symm)
  have hbad : pr (fun z : ((H × H) × H) × H => ¬ good z.2) ≤ eps (n*2+1) :=
    (Moments.pr_second _ _).le.trans hg
  have h₁ : eps (n*2+1) ≤ pr (fun z : ((H × H) × H) × H => P z.1 z.2 ∧ good z.2) := by
    refine le_trans ?_ (Cube.pr_replace (Q:=fun z => good z.2) h₀ hbad)
    rw [Ordered.eps_add',show eps 1=1/2 by norm_num [eps]]
    linarith
  rw [Cube.pr_pair_rev (fun z a => P z a ∧ good a)] at h₁
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => pr (fun z => P z a ∧ good a)) univ_nonempty
  have hp := h₁.trans (Law.avg_of_le _ (fun i _ => ha i (mem_univ _)))
  obtain ⟨_,_,hgood⟩ := Cube.pr_exists ((eps_pos _).trans_le hp)
  refine ⟨a,hgood,?_⟩
  rw [← Ordered.pr_bij e]
  simp only [Equiv.symm_apply_apply]
  exact hp.trans (Cube.pr_mono fun _ h => h.1)

def double (E : Point H → Prop) (e : (H × H) × H ≃ Point H) (a b : H) (z : Point H) :=
  E z ∧ E (e ((e.symm z).1,a)) ∧ E (e ((e.symm z).1,b))

theorem two (E : Point H → Prop) (e : (H × H) × H ≃ Point H)
    (he : eps n ≤ pr E) (good : H → Prop)
    (hg : pr (fun a => ¬ good a) ≤ eps (n*4+1)) :
    ∃ a b, good (b-a) ∧ eps (n*4+1) ≤ pr (double E e a b) := by
  obtain ⟨a,ha⟩ := Response.reference E e he
  have hb : pr (fun b => ¬ good (b-a)) ≤ eps (n*2*2+1) := by
    rw [Cube.pr_shift_sub (fun x => ¬ good x) a,show n*2*2=n*4 by ring]
    exact hg
  obtain ⟨b,hg',h⟩ := one _ e ha (fun b => good (b-a)) hb
  rw [show n*2*2=n*4 by ring] at h
  exact ⟨a,b,hg',h.trans (Cube.pr_mono fun _ h => ⟨h.1.1,h.1.2,h.2.1⟩)⟩

#print axioms two
end Cyclic.Orders.Joint.Probe
end
