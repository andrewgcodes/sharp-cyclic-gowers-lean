import OrdersReturnCancel

/-! Restore the original table, charging the image of one fixed matrix
only once. The last use of the atom lemma is in the outermost variable. -/
noncomputable section
namespace Cyclic.Orders.Return
open Finset Sharp Cube
open scoped Classical BigOperators
set_option autoImplicit false
variable {n l m r s k : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

open Ordered Module
variable {U : Type} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [FiniteDimensional ℚ V] {K : ℕ}

def restoreCost (m K : ℕ) := 10 * (1 + returnCost m * K) + (K+1)

lemma restore (hn : 2 ≤ n) (hk : 1 ≤ K) (ih : Drop.Lower m (r+1) K)
    {F : Tab (m+1) r H V} (hF : B (m+1) r n F)
    {T : Tab m r H U} (hT : B m r n T) (hu : finrank ℚ U ≤ n^(m+r+1))
    (N : H → U →ₗ[ℚ] V) (S : H → Prop)
    (hs : ∀ a, S a → E m r n (fun p x z => F (Fin.cons a p) x z - N a (T p x z)))
    {G : Tab m (r+1) H V} (hG : B m (r+1) n G)
    (h : eps n ≤ pr (fun q : Steps m H × H =>
      S q.2 ∧ ∀ x z, G q.1 x (Fin.cons q.2 z) = N q.2 (T q.1 x z))) :
    ∃ L : V →ₗ[ℚ] V, cost L ≤ restoreCost m K*n^(m+r+2) ∧
      E (m+1) r (restoreCost m K*n) (fun p x z => L (F p x z)) := by
  obtain ⟨P,hP,hg⟩ := ih hn G hG
  have hkn : n ≤ K*n := Nat.le_mul_of_pos_left _ hk
  obtain ⟨J,hJ,hj⟩ := recover (hn.trans hkn) hg (hT.mono hkn)
    (fun a => P.comp (N a)) S
    ((eps_le hkn).trans (h.trans (pr_mono fun q hq =>
      ⟨hq.1,fun x z => congrArg P (hq.2 x z)⟩)))
  let L := J.comp P
  refine ⟨L,?_,?_⟩
  · apply (Drop.composeCost P J).trans
    have hh := (hJ.trans hu).trans (Nat.pow_le_pow_right
      (by omega : 0 < n) (Nat.le_succ (m+r+1)))
    refine (Nat.add_le_add hP hh).trans ?_
    change K*n^(m+r+2) + n^(m+r+2) ≤ _
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  let l := n + returnCost m*(K*n)
  have hh : eps l ≤ pr (fun a => E m r l
      (slice (fun p x z => L (F p x z)) a)) := by
    apply (eps_le (Nat.le_add_left _ n)).trans (hj.trans (pr_mono ?_))
    rintro a ⟨ha,he⟩
    have hadd := ((hs a ha).map L).add he
    have heq : (fun p x z => L (F (Fin.cons a p) x z - N a (T p x z))) +
        (fun p x z => J ((P.comp (N a)) (T p x z))) =
        slice (fun p x z => L (F p x z)) a := by
      funext p x z
      simp only [Pi.add_apply,map_sub,L,LinearMap.comp_apply,slice,sub_add_cancel]
    rw [heq] at hadd
    exact hadd
  refine (B.atom (by unfold l; omega : 1 ≤ l)
    ((hF.map L).mono (by unfold l; omega)) hh).mono ?_
  have he : 10*l = 10*(1+returnCost m*K)*n := by unfold l; ring
  rw [he]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

#print axioms restore
end Cyclic.Orders.Return
end
