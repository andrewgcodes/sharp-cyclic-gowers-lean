import OrdersShortAgreementShifts

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [AddCommGroup X] {e k L n m : ℕ}

namespace Propagate

lemma depth_rate {r : ℕ → ℕ} (hr : Rate r) : Rate (fun n => depth (r n)) :=
  (hr.add ((hr.add hr).add (.const 1))).pow 2

lemma shift_rate (e : ℕ) : Rate (shiftCost e) :=
  ((Rate.self.add Rate.self).add (.const 1)).add
    ((Rate.self.add (cost_rate e Rate.self (Rate.const _))).add (.const 1))

lemma clean_rate (e : ℕ) {r : ℕ → ℕ} (hr : Rate r) :
    Rate (fun L => cleanCost e L (r L)) := by
  have hn := (Rate.self.add Rate.self).add (.const 1)
  have hd := depth_rate hn
  have hb := hd.add (.const 2)
  have hc := cost_rate e Rate.self
    ((Rate.const e).add ((hb.add (.const 1)).add (hd.add (.const 1))))
  exact ((Rate.self.add Rate.self).add ((hn.add hn).add (.const 1))).add (hb.add (hr.add hc))

lemma all_zero (e : ℕ) : All e 0 := by
  refine ⟨1,le_rfl,fun L _ => ⟨0,?_⟩⟩
  intro p a inst hp H hH F hF ht X fX hX hX₀ T S hT hS U hu hd x
  have h := hu (0,x)
  rw [delta_zero] at h
  rw [pow_one]
  refine h.enlarge ?_
  intro u h
  rcases mem_union.mp h with h|h
  · exact h
  obtain ⟨i,_,_⟩ := mem_biUnion.mp h
  exact Fin.elim0 i

theorem all_succ (hr : Drop e) (hi : All e k) : All e (k+1) := by
  obtain ⟨a,ha,hR⟩ := hr
  obtain ⟨b,hb,hI⟩ := hi
  let m := fun L => (shiftCost e L)^b
  let B := fun L => (cleanCost e L (m L))^a
  let A := fun L => (finalCost L (B L))^a
  have hm : Rate m := (shift_rate e).pow b
  have hB : Rate B := (clean_rate e hm).pow a
  have hA : Rate A := ((Rate.self.add hB).add (.const 1)).pow a
  obtain ⟨C,hC,hsize⟩ := (hA.add hB).add (.const 1)
  refine ⟨C,hC,?_⟩
  intro L hL
  obtain ⟨P₁,h₁⟩ := hI (shiftCost e L) (by unfold shiftCost;omega)
  obtain ⟨P₂,h₂⟩ := hR (cleanCost e L (m L)) (by unfold cleanCost;dsimp;omega)
  obtain ⟨P₃,h₃⟩ := hR (finalCost L (B L)) (by unfold finalCost;omega)
  refine ⟨max (P₁+P₂+P₃) (2^(depth (L+L+1))+1),?_⟩
  intro p j inst hp H hH F hF ht X fX hX hX₀ T S hT hS U hu hd x
  have hg : eps (L+L+1) ≤ Cube.pr (Good e (m L) F T S U) :=
    many_shifts h₁ (by omega) hF ht hX₀ hT hS hu hd
  have hc : ∀ y, N e (B L) F (S ∪ args T y) (U 0 - U y) :=
    compare h₂ (by omega) (by omega) hF ht hX₀ hT hS hg
  exact (finish h₃ (by omega) hF ht hX₀ hT hS hd hc x).mono (hsize L hL)

theorem all_orders (e : ℕ) : ∀ k : ℕ, All e k := by
  suffices Drop e by
    intro k
    induction k with
    | zero => exact all_zero _
    | succ k ih => exact all_succ this ih
  induction e with
  | zero => exact remove_zero
  | succ e ih =>
    apply remove_succ
    suffices ∀ k, All e k from this _
    intro k
    induction k with
    | zero => exact all_zero _
    | succ k ihk => exact all_succ ih ihk

#print axioms all_orders
end Propagate

end Cyclic.Orders.Agreement
end
