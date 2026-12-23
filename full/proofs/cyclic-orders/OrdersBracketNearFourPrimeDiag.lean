import OrdersNearFourBlockAPI
import OrdersApexNearFourProduct
import OrdersControlNearFourCompile
import OrdersLayersNearFourPairs

/-! The diagonal product consists of a fixed number of affine
restrictions. Multiplying their block readouts changes only the
constant in the dimension and bit scales. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Gowers Gowers.Glue
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p b d k s t A B C : ℕ}

namespace PrimeStep

theorem bounded_real {X : Type} {f : X → ℝ} (h : unit f) :
    Bdd (fun x => (f x:ℂ)) := fun x => by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact h x

theorem copies_pos (k : ℕ) : 1 ≤ copiesDiag k :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_pos _).ne')

theorem track_mul [NeZero p] (ht : 2 ≤ t) {g h : ZMod p → ℂ}
    (hg : Track b t A g) (hh : Track b t B h) (h₁ : Bdd g) (h₂ : Bdd h) :
    Track b t ((A+B)+(A+B)+1) (fun x => g x * h x) := by
  have hu : Block ((A+B)*t^(2*(b+1))+(A+B)*t^(2*(b+1))) ((A+B)*t^b+1)
      (fun x => g x*h x) :=
    Block.mul (hg.mono (Nat.le_add_right A B)) (hh.mono (Nat.le_add_left B A)) h₁ h₂
  unfold Track
  apply hu.mono
  · rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  rw [Nat.add_mul _ 1,Nat.one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (Nat.one_le_pow _ _ (by omega))

def diagCost (k C : ℕ) := copiesDiag k*C + (C + copiesDiag k)

theorem diagonal_track [Fact (Nat.Prime p)] (ht : 2 ≤ t) {G : X p k → ℝ}
    (hg : unit G) (he : ∀ (a : X p k) (φ : ZMod p →+ X p k),
      Track b t C (fun x => ↑(G (a+φ x))))
    (a : X p k) (u : Fin (copiesDiag k) → ZMod p) :
    Track b t (diagCost k C) (fun x => (diagonalProduct G a u x:ℂ)) := by
  let φ : ZMod p →+ X p k := AddMonoidHom.mk'
    (fun x _ => commonSlope k * x) (fun x y => funext fun _ => mul_add _ _ _)
  let v := fun (j : Fin (copiesDiag k)) (i : Fin k) => a i + u j
  let f := fun (j : Fin (copiesDiag k)) (x : ZMod p) => (G (v j + φ x) : ℂ)
  have h : ∀ j, Track b t C (f j) := fun j => he (v j) φ
  have hf : ∀ j, Bdd (f j) := fun j => bounded_real
    (f := fun x => G (v j + φ x)) (fun _ => hg _)
  have hv (x : ZMod p) (j : Fin (copiesDiag k)) :
      v j + φ x = (fun i => a i + (commonSlope k * x + u j)) := by
    funext i
    change a i + u j + commonSlope k * x = _
    rw [add_assoc,add_comm (u j)]
  have : Nonempty (Fin (copiesDiag k)) := ⟨⟨0,copies_pos k⟩⟩
  have htst : Block (Fintype.card (Fin (copiesDiag k)) * (C*t^(2*(b+1))))
      (C*t^b+Fintype.card (Fin (copiesDiag k))) (fun x => ∏ j, f j x) :=
    Block.prod (g := f) h hf
  rw [Fintype.card_fin] at htst
  have htst' : Track b t (diagCost k C) (fun x => ∏ j, f j x) := by
    unfold Track
    apply htst.mono
    · rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    calc
      _ ≤ (C + copiesDiag k)*t^b := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have heq : (fun x => (diagonalProduct G a u x:ℂ)) = (fun x => ∏ j, f j x) := by
    funext x
    simp only [f,hv,diagonalProduct,Complex.ofReal_prod]
  rw [heq]
  intro N _ r q
  exact htst' r q

def Local (b : ℕ) :=
  ∀ A : ℕ, 1 ≤ A → ∃ B C : ℕ, 1 ≤ B ∧ 1 ≤ C ∧
    ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ, ∀ {p d : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → 1 ≤ d → d ≤ 2 → ∀ {f : ZMod p → ℝ}, unit f →
        eps (A*t^b) ≤ energy (S (d := d+1) f) →
        ∃ G : X p (d+1) → ℝ, unit G ∧ eps (B*t^b) ≤ ip (S f) G ∧
          ∀ (a : X p (d+1)) (φ : ZMod p →+ X p (d+1)),
            Track b t C (fun x => ↑(G (a+φ x)))

theorem local_of_pairs (hb : 1 ≤ b) (hp : Pairs b) : Local b := by
  intro A ha
  obtain ⟨B,hB,hglue⟩ := glued_of_pairs b hb hp A ha
  obtain ⟨J,hJ,hreal⟩ := realize_arrays b hb B hB
  obtain ⟨C,hC,hcomp⟩ := compile b hb J hJ
  refine ⟨B,C,hB,hC,fun t ht => ?_⟩
  obtain ⟨P,hP⟩ := hglue t ht
  refine ⟨P,?_⟩
  intro p d _ hlarge hd hu f hf hE
  obtain ⟨G,hg,ha,hi⟩ := hP hlarge hd hu f hf hE
  exact ⟨G,hg,hi,hcomp ht (Nat.succ_pos d) (by omega) hg (hreal ht (by omega) ha)⟩

#print axioms track_mul
#print axioms diagonal_track
#print axioms local_of_pairs
end PrimeStep
end Cyclic.Orders.NearFour
end
