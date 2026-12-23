import OrdersPlaneFit

/-! Fix the completion only after the two fits hold on one
domain. Preserve a lower bound for the number of completions
in the saved domain for every surviving pair. -/
noncomputable section
namespace Cyclic.Orders.Joint.Plane
open Finset
open Cube (pr)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H E G : Type} [Fintype H] [Nonempty H] [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {r n m v a b c d : ℕ} {f : H → H → G}
    {x u : H → Coeff r} {D : H × H × H → Prop}

def has (D : H × H × H → Prop) (v : ℕ) (s t : H) :=
  eps v ≤ pr (fun z => D (t,s,z))

def fit (π : E →+ G) (n : ℕ) (x u : H → Coeff r) (f : H → H → G)
    (P : H × H → Prop) :=
  ∃ A : H → Coeff r →+ G, ∃ U : H → Coeff r → G,
  ∃ B : H → Coeff r →+ G, ∃ V : H → Coeff r → G,
    ∀ s t, P (s,t) →
      Close π (2^n) (f s t - (A s (x t)+U s (u t))) ∧
      Close π (2^n) (f s t - (B t (x s)+V t (u s)))

def toTrip (H : Type) : H × (H × H) ≃ H × H × H where
  toFun z := (z.2.2,z.2.1,z.1)
  invFun z := (z.2.2,z.2.1,z.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem trim (hp : eps v ≤ pr D) :
    eps (v+1) ≤ pr (fun z => has D (v+1) z.2.1 z.1 ∧ D z) := by
  have h := Catalogue.prune (fun q : H × H => fun z => D (q.2,q.1,z))
    (eps (v+1)) (eps_pos _).le
  rw [← Cube.pr_equiv (toTrip H) D] at hp
  rw [← Cube.pr_equiv (toTrip H) (fun z => has D (v+1) z.2.1 z.1 ∧ D z)]
  apply le_trans _ h
  rw [le_sub_iff_add_le]
  have he : eps (v+1)+eps (v+1) = eps v := by unfold eps;rw [pow_succ];field_simp;ring
  exact he.le.trans hp

theorem slice (hp : eps v ≤ pr D) (hl : laws π n x u f D) :
    ∃ z : H, ∃ P : H × H → Prop, (∀ s t, P (s,t) → D (t,s,z)) ∧
      eps v ≤ pr P ∧ fit π n x u f P := by
  obtain ⟨A,U,B,V,h⟩ := hl
  let Q := fun z (q : H × H) => D (q.2,q.1,z)
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun z => pr (Q z)) univ_nonempty
  rw [← Cube.pr_equiv (toTrip H) D] at hp
  change eps v ≤ pr (fun w : H × (H × H) => Q w.1 w.2) at hp
  rw [Cube.pr_pair Q] at hp
  exact ⟨z,Q z,fun _ _ h' => h',hp.trans (Law.avg_of_le _ (fun i _ => hz i (mem_univ _))),
    fun s => A (s,z),fun s => U (s,z),fun t => B (t,z),fun t => V (t,z),fun s t => h s t z⟩

theorem restore {P : H × H → Prop}
    (hs : ∀ s t, P (s,t) → has D v s t) (hp : eps n ≤ pr P) :
    eps (n+v) ≤ pr (fun z => P (z.2.1,z.1) ∧ D z) := by
  rw [← Cube.pr_equiv (toTrip H) (fun z => P (z.2.1,z.1) ∧ D z)]
  change eps (n+v) ≤ pr (fun z : H × (H × H) => P z.2 ∧ D (z.2.2,z.2.1,z.1))
  rw [← Ordered.pr_bij (Equiv.prodComm (H × H) H) (fun z : H × (H × H) =>
    P z.2 ∧ D (z.2.2,z.2.1,z.1))]
  have hh : eps (n+v) = eps n*eps v := by rw [eps,eps,eps,pow_add,div_mul_div_comm,one_mul]
  rw [hh]
  apply (mul_le_mul_of_nonneg_right hp (eps_pos _).le).trans
  exact Cube.pr_partial P (fun q z => P q ∧ D (q.2,q.1,z)) (fun q hq =>
    (hs _ _ hq).trans (Cube.pr_mono (fun _ h => ⟨hq,h⟩)))

#print axioms trim
#print axioms slice
#print axioms restore
end Cyclic.Orders.Joint.Plane
end
