import OrdersPlaneReal

/-! Fix one reference per coarse class by averaging, before
sampling any progression. The conditional pair law can then
be replaced by the ordinary uniform law on the first input. -/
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

def Both (P : H × H → Prop) (u : H → Coeff r) (ref : Coeff r → H) (s t : H) :=
  P (s,t) ∧ P (ref (u s),t)

theorem common {P : H × H → Prop} (u : H → Coeff r) (hp : eps n ≤ pr P) :
    ∃ ref : Coeff r → H, (∀ s, u (ref (u s)) = u s) ∧
      eps (2*n) ≤ pr (fun z : H × H => Both P u ref z.1 z.2) := by
  obtain ⟨ref,hu,h⟩ := Cells.reference (P:=fun s t => P (s,t))
    (Q:=fun _ _ _ => True) (δ:=0) u (fun s y _ => by simp [pr,Law.probability])
    (eps_pos n).le hp
  refine ⟨ref,hu,?_⟩
  rw [sub_zero,← eps_pow, mul_comm] at h
  exact h.trans (Cube.pr_mono (fun _ hx => ⟨hx.1,hx.2.1⟩))

theorem partners {P : H × H → Prop} (u : H → Coeff r) (hp : eps n ≤ pr P) :
    ∃ ref : Coeff r → H, (∀ s, u (ref (u s)) = u s) ∧
      eps (2*n+1) ≤ pr (fun s => eps (2*n+1) ≤ pr (Both P u ref s)) := by
  obtain ⟨ref,hu,h⟩ := common u hp
  have hh := Catalogue.prune (Both P u ref) (eps (2*n+1)) (eps_pos _).le
  have hm : pr (fun z : H × H => Both P u ref z.1 z.2) =
      pr (fun z : H × H => Both P u ref z.2 z.1) :=
    (Cube.pr_equiv (Equiv.prodComm H H) _).symm
  refine ⟨ref,hu,?_⟩
  have he : eps (2*n+1)+eps (2*n+1) = eps (2*n) := by
    unfold eps
    rw [pow_succ]
    field_simp
    ring
  have h₀ := (le_sub_iff_add_le.mpr (he.le.trans (h.trans_eq hm))).trans hh
  rw [Cube.pr_pair_rev (fun t s => eps (2*n+1) ≤ pr (Both P u ref s) ∧ Both P u ref s t)] at h₀
  apply h₀.trans
  rw [pr,Law.probability]
  apply Law.avg_mono
  intro s _
  split
  · exact (Cube.pr_range _).2
  rename_i he'
  simp only [he',false_and]
  simp [pr,Law.probability]

#print axioms partners
end Cyclic.Orders.Joint.Plane
end
