import OrdersBracketNearFourPrimeDiag
import OrdersControlNearFourCharacter

/-! Descend the order with real input. Every loss is a constant in
front of the fixed powers of t. Restore complex inputs at the end. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Gowers Gowers.Glue
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p b d k s t A B C : ℕ}

namespace PrimeStep

def RealAt (s b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], P ≤ p → ∀ {f : ZMod p → ℝ},
      unit f → eps (A*t^b) ≤ U s (fun x => ↑(f x)) →
      ∃ g, Track b t C g ∧ Bdd g ∧ eps (C*t^b) ≤ corr (fun x => ↑(f x)) g

theorem real_two (b : ℕ) : RealAt 2 b := by
  obtain ⟨C,hC,hchar⟩ := block_character
  intro A _
  refine ⟨C+A*2,by omega,fun t ht => ⟨0,?_⟩⟩
  intro p _ _ f hf hu
  obtain ⟨ξ,hξ⟩ := U2_correlation (bounded_real hf)
  have hc (j : ℕ) : C ≤ (C+A*2)*t^j :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hc' : Block C C (fun x => conj (chi ξ x)) := Block.conj (hchar ξ)
  have ht' : Track b t (C+A*2) (fun x => conj (chi ξ x)) := by
    intro N _ u q
    exact Block.mono (g := fun x => conj (chi ξ x)) hc' (hc (2*(b+1))) (hc b) u q
  refine ⟨fun x => conj (chi ξ x),?_,fun x => by rw [Complex.norm_conj,norm_chi],?_⟩
  · intro N _ u q
    exact ht' u q
  apply le_trans _ hξ
  apply le_trans _ (pow_le_pow_left₀ (eps_pos _).le hu 2)
  rw [← eps_pow]
  apply eps_le
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem real_next (hl : Local b) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (ih : RealAt (d+1) b) : RealAt (d+2) b := by
  intro A hA
  obtain ⟨B,C,hB,_,hlocal⟩ := hl (A*2^(d+2)) (Nat.mul_pos hA (by positivity))
  obtain ⟨E,hE,hind⟩ := ih (B*copiesDiag (d+1)) (Nat.mul_pos hB (copies_pos _))
  let M := diagCost (d+1) C + E
  let R := M+M+1
  have hR : E ≤ R := by unfold R M; omega
  refine ⟨R,hE.trans hR,fun t ht => ?_⟩
  obtain ⟨P,hP⟩ := hlocal t ht
  obtain ⟨Q,hQ⟩ := hind t ht
  refine ⟨max (d+2) (max P Q),?_⟩
  intro p _ hp f hf hu
  obtain ⟨hlarge,hPQ⟩ := max_le_iff.mp hp
  obtain ⟨hp₁,hp₂⟩ := max_le_iff.mp hPQ
  have henergy : eps ((A*2^(d+2))*t^b) ≤ energy (S (d := d+1) f) := by
    rw [Nat.mul_right_comm]
    exact energy_from_U (n := A*t^b) (d+1) hu
  obtain ⟨G,hg,hi,haff⟩ := hP hp₁ hd hd' hf henergy
  obtain ⟨a,u,hdiag⟩ := diagonal_lemma (Nat.succ_pos d) hlarge hf (B := G)
    (eps_pos _).le hi
  let V := diagonalProduct G a u
  have hv : unit V := diagonalProduct_bound hg a u
  have hnext : eps (B*copiesDiag (d+1)*t^b) ≤ U (d+1) (fun x => ↑(f x * V x)) := by
    rw [Nat.mul_right_comm,eps_pow]
    exact hdiag
  obtain ⟨F,hF,hb,hcorr⟩ := hQ hp₂ (unit_product hf hv) hnext
  have hV : Track b t (diagCost (d+1) C) (fun x => ↑(V x)) :=
    diagonal_track ht hg haff a u
  refine ⟨fun x => (V x:ℂ) * F x,track_mul ht hV hF (bounded_real hv) hb,?_,?_⟩
  · intro x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_one₀ (hv x) (norm_nonneg _) (hb x)
  apply (eps_le (Nat.mul_le_mul_right (t^b) hR)).trans
  simpa only [corr,Complex.ofReal_mul,mul_assoc] using hcorr

theorem real_descend (hl : Local b) (d : ℕ) (hd : d ≤ 2) : RealAt (d+2) b := by
  induction d with
  | zero => exact real_two b
  | succ d ih => exact real_next hl (Nat.succ_pos d) hd (ih (by omega))

theorem complex_of_real (h : RealAt s b) : PrimeAt s b := by
  intro A _
  obtain ⟨C,hC,hreal⟩ := h (A+1) (by omega)
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨P,hP⟩ := hreal t ht
  refine ⟨P,?_⟩
  intro p _ hp f hf hu
  let R := fun g : ZMod p → ℂ => Track b t C g ∧ Bdd g
  have hr (u : ZMod p → ℝ) (hb : unit u)
      (hU : eps (A*t^b)/2 ≤ U s (fun x => ↑(u x))) :
      ∃ g, R g ∧ eps (C*t^b) ≤ corr (fun x => ↑(u x)) g := by
    have h₁ : A*t^b+1 ≤ (A+1)*t^b := by
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
    have he : eps ((A+1)*t^b) ≤ eps (A*t^b)/2 :=
      (eps_le h₁).trans_eq (Fibre.bit_succ _)
    obtain ⟨g,hg,hb',hc⟩ := hP hp hb (he.trans hU)
    exact ⟨g,⟨hg,hb'⟩,hc⟩
  have hc (g) (hg : R g) : R (fun x => conj (g x)) :=
    ⟨Track.conj (b := b) (t := t) (C := C) (g := g) hg.1,fun x => by rw [Complex.norm_conj]; exact hg.2 x⟩
  obtain ⟨g,⟨hg,hb⟩,hcor⟩ := real_reduction s hr hc hf hu
  exact ⟨g,hg,hb,hcor⟩

end PrimeStep

theorem prime_of_pairs (b : ℕ) (hb : 1 ≤ b) (hp : Pairs b) : PrimeAt 4 b :=
  PrimeStep.complex_of_real (PrimeStep.real_descend (PrimeStep.local_of_pairs hb hp) 2 le_rfl)

#print PrimeAt
#print axioms PrimeStep.real_two
#print axioms PrimeStep.real_next
#print axioms PrimeStep.real_descend
#print axioms PrimeStep.complex_of_real
#print axioms prime_of_pairs
end Cyclic.Orders.NearFour
end
