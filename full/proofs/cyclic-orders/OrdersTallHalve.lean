import OrdersTallCounts

/-! Arithmetic halving at every label exponent
at least eight. The cost on actual labels remains linear in
their original budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open NearFour.Exact.Halve
open NearFour.Exact.Halve.Rates
variable [Scale] {A t m J H C s B : ℕ}


def Halving : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t →
    ∀ {L G I : Type} [AddCommGroup L] [AddCommGroup G] (S : Finset L) (P : Finset I),
    S.Nonempty → P.Nonempty → (S-S).card ≤ 2^(A*t^labelExp)*S.card →
    ∀ (M : L →+ (I → G)) (V : Set G), SymmZero V →
    (∀ i ∈ S, HalvingCover (sums (2^(t^wordExp)) (deltas (M i) P)) V (A*t^entropyExp)) →
    ∃ S' ⊆ S, ∃ P' ⊆ P, ∃ Z : Set G, SymmZero Z ∧
      S.card ≤ 2^(C*t^labelExp)*S'.card ∧ P.card ≤ 2^(C*t^entropyExp)*P'.card ∧
      (∀ i ∈ S', deltas (M i) P' ⊆ Z) ∧
      HalvingCover (sums (2^(t^wordExp)) Z) (sums (2^(C*t^wordExp)) V) (C*t^entropyExp)

lemma scale_cost (hs : s ≤ B*t) (hb : 1 ≤ B) {i : ℕ} (hi : i ≤ entropyExp) :
    (C+1)*s^i ≤ (C+1)*B^entropyExp*t^i := by
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left hs i).trans ((mul_pow _ _ _).le.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb hi)))

theorem uniform (h : LargeTall) : Halving := by
  intro A hA
  obtain ⟨C,hC,hlarge⟩ := h A hA
  let T := max A (2^20)
  let B := T + 2^(A*T^entropyExp)
  have hB : 1 ≤ B := hA.trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
  refine ⟨(C+1)*B^entropyExp,Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hB),?_⟩
  intro t ht L G I _ _ S P hS hP hd M V hv hcov
  obtain ⟨s,hs,hst,hsb,hcase⟩ :
      ∃ s, T ≤ s ∧ t ≤ s ∧ s ≤ B*t ∧ (t=s ∨ 2^(A*t^entropyExp) ≤ s) := by
    by_cases hT : T ≤ t
    · exact ⟨t,hT,le_rfl,Nat.le_mul_of_pos_left _ hB,.inl rfl⟩
    have hb : T ≤ B := Nat.le_add_right _ _
    exact ⟨B,hb,by omega,Nat.le_mul_of_pos_right _ (by omega),.inr
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (le_of_not_ge hT) entropyExp))).trans (Nat.le_add_left _ _))⟩
  have hd' : (S-S).card ≤ 2^(A*s^labelExp)*S.card :=
    hd.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hst _))))
  obtain ⟨hu,hh⟩ := max_le_iff.mp hs
  obtain ⟨S',hS',P',hP',Z,hz,h₁,h₂,hz',h₃⟩ := hlarge s hh hu S P hS hP hd' M
    (sums (2^(s^wordExp)) V) (hv.iter _)
    (fun i hi => raise_cover (deltas_symm _ hP) hv hA (hcov i hi) (by omega) hcase)
  have he : C*s^labelExp ≤ (C+1)*B^entropyExp*t^labelExp :=
    (Nat.mul_le_mul_right _ (Nat.le_succ C)).trans (scale_cost hsb hB (Nat.le_add_right _ _))
  have hf : C*s^entropyExp ≤ (C+1)*B^entropyExp*t^entropyExp :=
    (Nat.mul_le_mul_right _ (Nat.le_succ C)).trans (scale_cost hsb hB le_rfl)
  have hg : C*s^wordExp+s^wordExp ≤ (C+1)*B^entropyExp*t^wordExp := by
    rw [← Nat.succ_mul]
    exact scale_cost hsb hB (Nat.le_add_left _ _)
  refine ⟨S',hS',P',hP',Z,hz,?_,?_,hz',?_⟩
  · exact h₁.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))
  · exact h₂.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hf))
  rw [← sums_mul,← pow_add] at h₃
  exact h₃.mono (sums_order hz.1 (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hst _)))
    (sums_order hv.1 (Nat.pow_le_pow_right (by decide) hg)) hf


theorem halving : Halving := uniform (retain_large retention)

#print axioms halving

end Cyclic.Orders.Joint.Tall
end
