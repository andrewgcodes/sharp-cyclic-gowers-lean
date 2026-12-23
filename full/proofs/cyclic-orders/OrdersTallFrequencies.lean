import OrdersTallCover
import OrdersOrderedExactFour

/-! Convert the covering bound to a list of characters.
The number of characters is charged to the label exponent
and each coefficient fits the larger test radius. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open NearFour.Exact.SlopeProof
open U3.Denom
open U3.Predict (InBox)
variable [Scale] {p n t r d A C : ℕ}


lemma radix_large (ht : 2 ≤ t) : 512 ≤ t^wordExp :=
  (Nat.pow_le_pow_left ht 9).trans (Nat.pow_le_pow_right (by omega) word_lower)

lemma radix_enough (ht : 2 ≤ t) :
    A*t^entropyExp+3 < t^wordExp/4/2*(dimCost A*t^labelExp) := by
  have h₁ : t^wordExp ≤ 12*(t^wordExp/4/2) := by have := radix_large ht;omega
  have h₂ := Nat.mul_le_mul_right ((A+1)*t^labelExp) h₁
  have h₃ : 512 ≤ t^labelExp*t^wordExp :=
    (radix_large ht).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  rw [show t^entropyExp=t^labelExp*t^wordExp from pow_add ..]
  unfold dimCost
  nlinarith only [h₂,h₃,Nat.zero_le (A*(t^labelExp*t^wordExp))]

lemma radix_digits (ht : 2 ≤ t) :
    8*(dimCost A*t^labelExp)^2+A*t^entropyExp+3 ≤ t^wordExp*(digitCost A*t^labelExp) := by
  have h := Nat.mul_le_mul_left (8*(dimCost A)^2*t^labelExp)
    (Nat.pow_le_pow_right (show 0 < t by omega) (show labelExp ≤ wordExp from Nat.le_succ _))
  have h' : 1 ≤ t^labelExp*t^wordExp := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  rw [show t^entropyExp=t^labelExp*t^wordExp from pow_add ..]
  unfold digitCost
  nlinarith only [h,h']

lemma radix_prep (A : ℕ) : ∃ T : ℕ, ∀ t ≥ T, 2 ≤ t →
    1001*(A*t^entropyExp) ≤ 2^(t^wordExp/4) ∧
    A*t^entropyExp * (2^(t^wordExp/4) * 2^(t^wordExp/4)) ≤ 2^(t^wordExp) ∧
    32*(dimCost A*t^labelExp)*2^(t^wordExp/4/2) ≤ 2^(t^wordExp/4) := by
  open Filter in
    apply eventually_atTop.1
    filter_upwards [NearFour.Extract.eventually_small (1001*A) entropyExp,
      NearFour.Extract.eventually_small (32*dimCost A) labelExp] with t h1 h2 ht
    have h3 : t^wordExp ≥ 256*t := by
      rw [show wordExp = labelExp+1 from rfl,pow_succ]
      exact Nat.mul_le_mul_right t ((Nat.pow_le_pow_left ht 8).trans (Nat.pow_le_pow_right (by omega) label_lower))
    have h4 : A*t^entropyExp ≤ 2^t := by rw [mul_assoc] at h1;omega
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

theorem cover_frequencies (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
      ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
      ∀ S : Finset (ZMod p), 0 ∈ S → ((2^(t^wordExp) : ℕ) • S).card ≤ 2^(A*t^entropyExp) →
      ∃ d ≤ C*t^labelExp, ∃ δ : Fin d → ZMod p, ∀ x ∈ S, InBox (t^wordExp) δ x := by
  obtain ⟨T,hT⟩ := radix_prep A
  let C : ℕ := totalCost A + 2^(A*T^entropyExp)
  refine ⟨C,by unfold C totalCost; exact (Nat.succ_pos _).trans (Nat.le_add_right _ _),fun t ht => ⟨2^(A*t^entropyExp+3)+1,?_⟩⟩
  intro p _ hp S hS hh
  have h₀ : 1 ≤ t^labelExp := Nat.one_le_pow _ _ (by omega)
  by_cases ht' : T ≤ t
  · obtain ⟨h1,h2,h3⟩ := hT t ht' ht
    obtain ⟨r,hr,W,b,hw,hb⟩ := lattice (J := A*t^entropyExp) (m := t^wordExp/4)
      (k := dimCost A*t^labelExp) hp hS hh (Nat.mul_pos hA (by positivity)) h1 h2
      (by have := radix_large ht;omega) h3 (radix_enough ht)
    have hu := hw.trans (Nat.pow_le_pow_right (by decide) (radix_digits ht))
    obtain ⟨d,hd,γ,hγ⟩ := split (by have := radix_large ht;omega : 2 ≤ t^wordExp) W b hu hb
    refine ⟨d,hd.trans ?_,γ,hγ⟩
    unfold C totalCost
    rw [add_mul,add_mul,add_mul,one_mul,mul_assoc]
    omega
  · have hh' : S.card ≤ 2^(A*t^entropyExp) := by
      have hs := nsmul_subset_nsmul_right hS (show 1 ≤ 2^(t^wordExp) from Nat.one_le_two_pow)
      rw [one_smul] at hs
      exact (card_le_card hs).trans hh
    let e := S.equivFin.symm
    have hm : S.card ≤ C*t^labelExp := hh'.trans ((Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega : t ≤ T) entropyExp))).trans
        ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ h₀)))
    refine ⟨_,hm,fun i => (e i).val,fun x hx => ?_⟩
    let i := S.equivFin ⟨x,hx⟩
    refine ⟨Pi.single i 1,fun j => ?_,?_⟩
    · simp only [Pi.single_apply]
      split <;> simp [Nat.one_le_two_pow]
    · simp [Pi.single_apply,ite_smul,e,i]

#print axioms radix_enough
#print axioms radix_digits
#print axioms radix_prep
#print axioms cover_frequencies

end Cyclic.Orders.Joint.Tall
end
