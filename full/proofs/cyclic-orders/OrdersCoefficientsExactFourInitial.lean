import OrdersCoefficientsExactFourInitialTest
import OrdersCoefficientsExactFour
import OrdersMomentsExactFourInitialDefs

/-! The row-to-local-test step in the relative quadratic theorem.
The list contains the original progression, the frequencies of the
coordinate model, the rounded coefficients, the constant and the
single skew correction. All losses are uniform in their integer sizes. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Initial

variable {p r d n a : ℕ}

lemma list (U : Fin d → ZMod p) (A : Fin r → ZMod p) (b : Fin r → ℤ) (c : ℤ) :
    ∃ (e : ℕ) (V : Fin e → ZMod p), e ≤ d+r+r+3 ∧ (∀ i, U i ∈ Set.range V) ∧
      Skew.Contains V A b ∧ (c:ZMod p) ∈ Set.range V := by
  let S := univ.image U ∪ univ.image A ∪ univ.image (fun i => (b i:ZMod p))
  let T := insert 1 (insert (Skew.total A b : ZMod p) (insert (c:ZMod p) S))
  have hi {k : ℕ} (u : Fin k → ZMod p) : (univ.image u).card ≤ k :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  have hs : S.card ≤ d+r+r := (card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (hi U) (hi A))) (hi _))
  have ht : T.card ≤ d+r+r+3 := by
    have h₁ := card_insert_le (c:ZMod p) S
    have h₂ := card_insert_le (Skew.total A b : ZMod p) (insert (c:ZMod p) S)
    have h₃ := card_insert_le (1:ZMod p) (insert (Skew.total A b : ZMod p) (insert (c:ZMod p) S))
    unfold T
    omega
  refine ⟨T.card,Saturate.tuple T,ht,?_,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    rw [Saturate.tuple_range]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))))
  · rw [Saturate.tuple_range]; exact mem_insert_self _ _
  · intro i
    rw [Saturate.tuple_range]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))))
  · intro i
    rw [Saturate.tuple_range]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))))
  · rw [Saturate.tuple_range]; exact mem_insert_of_mem (mem_insert_self _ _)
  · rw [Saturate.tuple_range]; exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))

lemma dim_bits (ha : 1 ≤ a) : a*n^2 ≤ 2^(2*(a*n)) := by
  rw [sq,← mul_assoc,two_mul,pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le
    ((Nat.le_mul_of_pos_left n ha).trans Nat.lt_two_pow_self.le)

end Initial

theorem initial_step (h : GraphCoordinates) : InitialStep := by
  intro B hB
  obtain ⟨c,hc,hh⟩ := h B hB
  let a := B+c*(1+B)
  have ha : B ≤ a := Nat.le_add_right _ _
  have hca : c ≤ a := (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+B)).trans
    (Nat.le_add_left _ _)
  have ha' : 1 ≤ a := hB.trans ha
  refine ⟨10*a,by omega,fun n hn => ⟨0,?_⟩⟩
  intro p _ _ d hd f U P hf hp D ξ hD hmass hcover
  obtain ⟨S,hs,hS,r,hr,A,b,v,m,hm,he⟩ := hh n hn hd D ξ U hD hcover
  let b' := fun i => round (b i)
  obtain ⟨e,V,hV,hu,hcontains,hv⟩ := Initial.list U A b' (round v)
  have hn' : n ≤ a*n := Nat.le_mul_of_pos_left _ ha'
  have hs' : c*n ≤ a*n := Nat.mul_le_mul_right _ hca
  have hB' : B*n ≤ a*n := Nat.mul_le_mul_right _ ha
  have hd' : d ≤ a*n^2 := hd.trans (Nat.mul_le_mul_right _ ha)
  have hr' : r ≤ a*n^2 := by
    have hnd : n+d ≤ (1+B)*n^2 := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add (Nat.le_self_pow (by decide) _) hd
    apply hr.trans ((Nat.mul_le_mul_left _ hnd).trans ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hn2 : 1 ≤ a*n^2 := Nat.mul_pos ha' (by positivity)
  have he' : e ≤ 10*a*n^2 := by rw [mul_assoc]; omega
  have hr'' : r ≤ 10*a*n^2 := by rw [mul_assoc]; omega
  refine ⟨e,he',r,hr'',V,A,b',hcontains,?_⟩
  refine Initial.of_coordinates hf A b v m (hn.trans hn') (by rw [mul_assoc])
    (hd'.trans (Initial.dim_bits ha')) (hr'.trans (Initial.dim_bits ha')) hu ?_
    ((eps_le hs').trans hS) (hmass.restrict hB' hs) hcontains hv ?_ he
  · intro x hx
    obtain ⟨z,hz,he⟩ := hp x hx
    exact ⟨z,fun i => (hz i).trans (Nat.pow_le_pow_right (by decide) hB'),he⟩
  · exact fun x i => (hm x i).trans (Nat.pow_le_pow_right (by decide) hs')

#print InitialStep
#check initial_step
#print axioms initial_step
end Cyclic.Orders.NearFour.Exact
end
