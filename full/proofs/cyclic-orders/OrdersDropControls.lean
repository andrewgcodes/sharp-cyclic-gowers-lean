import OrdersDropStack

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  [FiniteDimensional ℚ V] [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  {m r n t s K : ℕ} {T : Tab m r H U} {A : H → Prop} {M : H → U →ₗ[ℚ] V}

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
lemma Data.popular (d : Data n t T A M) (hA : eps t ≤ pr A) :
    ∃ i, eps (3*t+2*n) ≤ pr (d.good i) := by
  let P := fun w : Trio H => A w.1 ∧ A w.2.1 ∧ A w.2.2
  have hp : eps (3*t) ≤ pr P := by
    rw [show 3*t = t+(t+t) by omega,eadd,eadd]
    unfold P
    rw [indep A (fun z : H × H => A z.1 ∧ A z.2),indep]
    exact mul_le_mul hA (mul_le_mul hA hA (epos t).le (pr_range A).1)
      (mul_nonneg (epos t).le (epos t).le) (pr_range A).1
  exact freeze (l:=2*n) P d.color (by simp [Ordered.Idx,two_mul,pow_add]) hp

def controlCost (s K : ℕ) :=
  K + K*(2*K) + ((3*K+2+1)*(s+1)+1+3*s) + s*(6+10*K)

lemma density_budget (s K : ℕ) (hn : 2 ≤ n) :
    (3*(K*n)+2*n+1)*(s+1)+1+3*n*s ≤ controlCost s K*n := by
  calc
    _ ≤ (3*(K*n)+2*n+n)*(s+1)+n+3*n*s := by gcongr <;> omega
    _ = ((3*K+2+1)*(s+1)+1+3*s)*n := by ring
    _ ≤ _ := Nat.mul_le_mul_right n (by unfold controlCost; omega)

lemma control (d : Data n (K*n) T A M) (hn : 2 ≤ n) (hs : 1 ≤ s) (hK : 1 ≤ K)
    (hd : finrank ℚ U ≤ K*n^s) (hA : eps (K*n) ≤ pr A) :
    ∃ C : Controls (Fin s → V) (controlCost s K*n) (controlCost s K*n^(s+1)) T A M,
      ∀ w, C.P w → (∃ w', C.ref (total w) = sumMap M w' ∧ total w' = total w ∧
        A w'.1 ∧ A w'.2.1 ∧ A w'.2.2) ∧
        E m r (4*n+6*(K*n)) (readout T (sumMap M w - C.ref (total w))) := by
  obtain ⟨i,hi⟩ := d.popular hA
  have hr (u : H) : ∃ R : U →ₗ[ℚ] V,
      (∃ w, d.good i w ∧ total w = u) → ∃ w, d.good i w ∧ total w = u ∧ sumMap M w = R := by
    by_cases h : ∃ w, d.good i w ∧ total w = u
    · obtain ⟨w,hw,hu⟩ := h
      exact ⟨sumMap M w,fun _ => ⟨w,hw,hu,rfl⟩⟩
    · exact ⟨0,fun he => (h he).elim⟩
  choose ref href using hr
  let N : Trio H → U →ₗ[ℚ] V := fun w => sumMap M w - ref (total w)
  obtain ⟨W,j,Q,hW,hQ,hq⟩ := compare_totals (d.good i) hi N hd hs hK hn
  let tag := fun w k => d.tag (j k) w
  have hcard : Fintype.card (Fin s → Ordered.Idx n × Ordered.Idx n × Ordered.Idx n)
      ≤ 2^(3*n*s) := by
    simp only [Fintype.card_fun,Fintype.card_prod,Ordered.Idx,Fintype.card_fin]
    rw [pow_mul,show 3*n = n+(n+n) by omega,pow_add,pow_add]
  obtain ⟨v,hv⟩ := freeze Q tag hcard hQ
  let Q' := fun w => Q w ∧ tag w = v
  have he (w) (hw : Q' w) : (∃ w', ref (total w) = sumMap M w' ∧ total w' = total w ∧
        A w'.1 ∧ A w'.2.1 ∧ A w'.2.2) ∧
        E m r (4*n+6*(K*n)) (readout T (sumMap M w - ref (total w))) := by
    have hg := (hq w hw.1).1
    obtain ⟨w',hg',hu,hm⟩ := href _ ⟨w,hg,rfl⟩
    rw [← hm]
    exact ⟨⟨w',rfl,hu,hg'.1⟩,d.compareError hg hg' hu⟩
  refine makeControls d i j Q' ((emono (density_budget s K hn)).trans hv)
    (fun w hw => ⟨(hq w hw.1).1,(hq w hw.1).2.1⟩)
    (fun _ _ hw hw' k => congrFun (hw.2.trans hw'.2.symm) k)
    ref W (fun u => (hW u).trans (Nat.mul_le_mul_right _ (by unfold controlCost; omega)))
    (fun w hw x hx => ?_) ?_ he
  · apply (hq w hw.1).2.2 x
    intro k
    simp only [N,LinearMap.sub_apply,move_total,hx k]
  · rw [show s*(6*n+10*(K*n)) = s*(6+10*K)*n by ring]
    exact Nat.mul_le_mul_right _ (by unfold controlCost; omega)

end Cyclic.Orders.Drop
end
