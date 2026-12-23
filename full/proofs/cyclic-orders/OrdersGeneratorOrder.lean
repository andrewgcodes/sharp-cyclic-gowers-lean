import OrdersDenomGridUniform
import OrdersPromoteExactFourCore
import OrdersDenomNearFourFrame
import Mathlib.GroupTheory.OrderOfElement

/-! A bounded order after every sum of at most K selected elements
gives one small common multiple. Only one element per possible
order is needed. The intersection need not be torsion-free. -/
noncomputable section
namespace Cyclic.Orders.Joint.Short
open Finset Function
open NearFour.Exact
open NearFour.Exact.DenomGrid (select_values toggle bits_lcm)
open NearFour.Anchor (Free read read_apply input relation)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {X G : Type} [AddCommGroup G] {K : ℕ}

lemma order_bounds {x : G} (h : ∃ d : ℕ, 1 ≤ d ∧ d ≤ K ∧ d • x = 0) :
    0 < addOrderOf x ∧ addOrderOf x ≤ K := by
  obtain ⟨d,hd,hk,hx⟩ := h
  have he := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
  have h₀ : addOrderOf x ≠ 0 := by
    intro hz
    rw [hz,zero_dvd_iff] at he
    omega
  exact ⟨Nat.pos_of_ne_zero h₀,(Nat.le_of_dvd hd he).trans hk⟩

theorem order_lcm [Fintype X] (f : X → G)
    (hb : ∀ s : Finset X, 0 < addOrderOf (∑ i ∈ s, f i) ∧
      addOrderOf (∑ i ∈ s, f i) ≤ K) :
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ K^2 ∧ ∀ i, D • f i = 0 := by
  let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a=b)
  let d := fun s : Unit → Finset X => addOrderOf (∑ i ∈ s (), f i)
  have hd (s : Unit → Finset X) (j : Unit) (i : X) :
      d (update s j {i}) ∣ d s * d (toggle j i s) := by
    cases j
    let t := toggle () i s
    have h₁ : (d s*d t) • (∑ l ∈ s (), f l) = 0 := by
      rw [mul_comm,mul_smul,show d s • (∑ l ∈ s (), f l) = 0 from addOrderOf_nsmul_eq_zero _,smul_zero]
    have h₂ : (d s*d t) • (∑ l ∈ t (), f l) = 0 := by
      rw [mul_smul,show d t • (∑ l ∈ t (), f l) = 0 from addOrderOf_nsmul_eq_zero _,smul_zero]
    change d (update s () {i}) ∣ d s * d t
    rw [show d (update s () {i}) = addOrderOf (f i) by simp [d],addOrderOf_dvd_iff_nsmul_eq_zero]
    by_cases hi : i ∈ s ()
    · rw [show t () = (s ()).erase i by simp [t,toggle,hi]] at h₂
      rw [← add_sum_erase _ _ hi,smul_add,h₂,add_zero] at h₁
      exact h₁
    rw [show t () = insert i (s ()) by simp [t,toggle,hi],sum_insert hi,smul_add,h₁,add_zero] at h₂
    exact h₂
  have h := bits_lcm d (fun s => (hb (s ())).1.ne') (fun s => (hb (s ())).2) hd
  have h' : (univ.lcm fun i => addOrderOf (f i)) ≤ K^2 := by simpa [d] using h
  refine ⟨_,Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr ?_),h',fun i => ?_⟩
  · intro i _
    simpa using (hb {i}).1.ne'
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_lcm (mem_univ i))

theorem uniform_order {S : Set X} [AddCommGroup X] (h₀ : 0 ∈ S) (hK : 1 ≤ K)
    (q : X → G)
    (h : ∀ x ∈ sums K S, ∃ d : ℕ, 1 ≤ d ∧ d ≤ K ∧ d • q x = 0)
    (ha : ∀ x ∈ sums K S, ∀ y ∈ sums K S, x+y ∈ sums K S → q (x+y) = q x + q y) :
    ∃ D : ℕ, 1 ≤ D ∧ D ≤ K^2 ∧ ∀ x ∈ S, D • q x = 0 := by
  have hq (u : S) := order_bounds (h u (sums_single h₀ hK u.property))
  obtain ⟨s,hs,v,hv⟩ := select_values (fun u : S => addOrderOf (q u))
    (fun u => (hq u).1) (fun u => (hq u).2)
  let g := fun i => (v i).val
  have hm (T : Finset s) : ∑ i ∈ T, g i ∈ sums K S :=
    sums_order h₀ ((card_le_univ T).trans ((Fintype.card_coe s).le.trans hs)) (sums_mem T g (fun i _ => (v i).property))
  have he (T : Finset s) : ∑ i ∈ T, q (g i) = q (∑ i ∈ T, g i) := by
    induction T using Finset.induction_on with
    | empty =>
      have h0 := sums_null h₀ K
      have h' := ha 0 h0 0 h0 (by simpa using h0)
      rw [zero_add] at h'
      simpa using (add_left_cancel (show q 0 + 0 = q 0 + q 0 by rw [add_zero];exact h'))
    | @insert a T hi ih =>
      have hh := hm (insert a T)
      rw [sum_insert hi] at hh
      rw [sum_insert hi,sum_insert hi,ih,ha _ (sums_single h₀ hK (v a).property) _ (hm T) hh]
  obtain ⟨D,hD,hd,he'⟩ := order_lcm (K:=K) (fun i => q (g i)) (by
    intro T
    rw [he]
    exact order_bounds (h _ (hm T)))
  refine ⟨D,hD,hd,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := hv ⟨x,hx⟩
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,show addOrderOf (q x) = addOrderOf (q (g i)) from hi]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (he' i)

#print axioms uniform_order
end Cyclic.Orders.Joint.Short
end
