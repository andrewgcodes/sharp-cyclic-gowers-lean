import OrdersOrderedExactFourChart
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {p n t r d A C : ℕ}

namespace SlopeProof
open U3.Denom
open U3.Predict (InBox)

variable {k J m : ℕ}

theorem split {S : Finset (ZMod p)} (hn : 2 ≤ n) (W : Fin r → ℕ) (b : Fin r → ZMod p)
    (hw : (∏ i, (1+W i)) ≤ 2^(n*k))
    (h : ∀ x ∈ S, ∃ z : Fin r → ℤ, (∀ i, (z i).natAbs ≤ W i) ∧ x = ∑ i, z i • b i) :
    ∃ d ≤ k+2*r+1, ∃ δ : Fin d → ZMod p, ∀ x ∈ S, InBox n δ x := by
  let a := -(∑ i, (W i:ℤ) • b i)
  let γ : Fin (dim n W+1) → ZMod p := Fin.cons a (gen n W b)
  refine ⟨_,Nat.add_le_add_right (Extract.dim_bound hn W hw) 1,γ,fun x hx => ?_⟩
  obtain ⟨z,hz,he⟩ := h x hx
  let u : Fin (dim n W + 1) → ℤ := Fin.cons 1 (digits n 1 W z)
  refine ⟨u,?_,?_⟩
  · rw [Fin.forall_fin_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ]
    exact ⟨Nat.one_le_two_pow,digits_bound n 1 W z⟩
  · rw [Fin.sum_univ_succ]
    simp only [u,γ,Fin.cons_zero,Fin.cons_succ,one_smul]
    rw [split_frequency_value hn W _ hz]
    simp only [a,add_smul,sum_add_distrib]
    exact he.trans (by abel)

def dimCost (A : ℕ) := 24*(A+1)
def digitCost (A : ℕ) := 8*(dimCost A)^2 + A + 3
def totalCost (A : ℕ) := digitCost A + 2*dimCost A + 1

lemma large (ht : 2 ≤ t) : 512 ≤ t^9 := Nat.pow_le_pow_left ht 9

lemma enough (ht : 2 ≤ t) :
    A*t^17+3 < t^9/4/2*(dimCost A*t^8) := by
  have h₁ : t^9 ≤ 12*(t^9/4/2) := by have := large ht;omega
  have h₂ := Nat.mul_le_mul_right ((A+1)*t^8) h₁
  have h₃ := Nat.pow_le_pow_left ht 17
  unfold dimCost
  nlinarith only [h₂,h₃]

lemma digits (ht : 2 ≤ t) :
    8*(dimCost A*t^8)^2+A*t^17+3 ≤ t^9*(digitCost A*t^8) := by
  have h := Nat.mul_le_mul_left (8*(dimCost A)^2)
    (Nat.pow_le_pow_right (show 0 < t by omega) (show 16 ≤ 17 by decide))
  have h' := Nat.one_le_pow 17 t (by omega)
  unfold digitCost
  nlinarith only [h,h']

lemma prep (A : ℕ) : ∃ T : ℕ, ∀ t ≥ T, 2 ≤ t →
    1001*(A*t^17) ≤ 2^(t^9/4) ∧
    A*t^17 * (2^(t^9/4) * 2^(t^9/4)) ≤ 2^(t^9) ∧
    32*(dimCost A*t^8)*2^(t^9/4/2) ≤ 2^(t^9/4) := by
  open Filter in
    apply eventually_atTop.1
    filter_upwards [Extract.eventually_small (1001*A) 17,
      Extract.eventually_small (32*dimCost A) 8] with t h1 h2 ht
    have h3 : t^9 ≥ 256*t := by
      rw [show 9 = 8+1 from rfl,pow_succ]
      exact Nat.mul_le_mul_right t (Nat.pow_le_pow_left ht 8)
    have h4 : A*t^17 ≤ 2^t := by rw [mul_assoc] at h1;omega
    refine ⟨?_,?_,?_⟩
    · rw [← mul_assoc]
      exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · apply (Nat.mul_le_mul_right _ h4).trans
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [← mul_assoc 32]
      apply (Nat.mul_le_mul_right _ h2).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem frequencies (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
      ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      ∀ S : Finset (ZMod p), 0 ∈ S → ((2^(t^9) : ℕ) • S).card ≤ 2^(A*t^17) →
      ∃ d ≤ C*t^8, ∃ δ : Fin d → ZMod p, ∀ x ∈ S, InBox (t^9) δ x := by
  obtain ⟨T,hT⟩ := prep A
  let C : ℕ := totalCost A + 2^(A*T^17)
  refine ⟨C,by unfold C totalCost; exact (Nat.succ_pos _).trans (Nat.le_add_right _ _),fun t ht => ⟨2^(A*t^17+3)+1,?_⟩⟩
  intro p _ hp S hS hh
  have h₀ : 1 ≤ t^8 := Nat.one_le_pow _ _ (by omega)
  by_cases ht' : T ≤ t
  · obtain ⟨h1,h2,h3⟩ := hT t ht' ht
    obtain ⟨r,hr,W,b,hw,hb⟩ := lattice (J := A*t^17) (m := t^9/4)
      (k := dimCost A*t^8) hp hS hh (Nat.mul_pos hA (by positivity)) h1 h2
      (by have := large ht;omega) h3 (enough ht)
    have hu := hw.trans (Nat.pow_le_pow_right (by decide) (digits ht))
    obtain ⟨d,hd,γ,hγ⟩ := split (by have := large ht;omega : 2 ≤ t^9) W b hu hb
    refine ⟨d,hd.trans ?_,γ,hγ⟩
    unfold C totalCost
    rw [add_mul,add_mul,add_mul,one_mul,mul_assoc]
    omega
  · have hh' : S.card ≤ 2^(A*t^17) := by
      have hs := nsmul_subset_nsmul_right hS (show 1 ≤ 2^(t^9) from Nat.one_le_two_pow)
      rw [one_smul] at hs
      exact (card_le_card hs).trans hh
    let e := S.equivFin.symm
    have hm : S.card ≤ C*t^8 := hh'.trans ((Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega : t ≤ T) 17))).trans
        ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ h₀)))
    refine ⟨_,hm,fun i => (e i).val,fun x hx => ?_⟩
    let i := S.equivFin ⟨x,hx⟩
    refine ⟨Pi.single i 1,fun j => ?_,?_⟩
    · simp only [Pi.single_apply]
      split <;> simp [Nat.one_le_two_pow]
    · simp [Pi.single_apply,ite_smul,e,i]

end SlopeProof
end Cyclic.Orders.NearFour.Exact
end
