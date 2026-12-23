import OrdersDescentNP
import ShortLiftCompression

/-! Cost of functions as sums of bounded integral multiples of genuine
nil-polynomials. The number of terms is the radius. Scalar changes are
absorbed by the unrestricted real readouts without altering this radius. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {e L r s M : ℕ} {f g : H → ℝ}

def NPBudget (e L r : ℕ) (f : H → ℝ) : Prop :=
  ∃ (z : Fin r → H → ℤ) (F : Fin r → H → ℝ), (∀ i x, |z i x| ≤ (2:ℤ)^L) ∧
    (∀ i, NP e L (F i)) ∧ ∀ x, f x = ∑ i, (z i x : ℝ) * F i x

namespace NPBudget

lemma zero (H : Type) [AddCommGroup H] (e L r : ℕ) : NPBudget e L r (0 : H → ℝ) :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => by simp,fun _ => NP.const H e L 0,
    fun _ => by simp⟩

lemma scale (h : NPBudget e L r f) (c : ℝ) : NPBudget e L r (c • f) := by
  obtain ⟨z,F,hz,hF,he⟩ := h
  refine ⟨z, fun i => c • F i, hz, fun i => (hF i).smul c, fun x => ?_⟩
  simp only [Pi.smul_apply,he,smul_eq_mul,mul_sum,mul_left_comm c]

lemma add (hf : NPBudget e L r f) (hg : NPBudget e L s g) : NPBudget e L (r+s) (f+g) := by
  obtain ⟨z,F,hz,hF,he⟩ := hf
  obtain ⟨w,G,hw,hG,ha⟩ := hg
  let a := Fin.addCases (motive := fun _ => H → ℤ) z w
  let b := Fin.addCases (motive := fun _ => H → ℝ) F G
  refine ⟨a,b,?_,?_,fun x => ?_⟩
  · intro i
    cases i using Fin.addCases
    · simpa only [a, Fin.addCases_left] using hz _
    · simpa only [a, Fin.addCases_right] using hw _
  · intro i
    cases i using Fin.addCases
    · simpa only [b, Fin.addCases_left] using hF _
    · simpa only [b, Fin.addCases_right] using hG _
  rw [Fin.sum_univ_add, Pi.add_apply,he,ha]
  simp only [a,b,Fin.addCases_left,Fin.addCases_right]

lemma mono (hf : NPBudget e L r f) (h : r ≤ s) : NPBudget e L s f := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [add_zero] using hf.add (zero H e L t)

end NPBudget

def npBalls (H : Type) [AddCommGroup H] (e L : ℕ) : Balls (H → ℝ) where
  near := NPBudget e L
  zero := NPBudget.zero H e L
  inv := fun h => by simpa only [neg_one_smul] using h.scale (-1)
  mono := fun h hf => hf.mono h
  triangle := fun hf hg => hf.add hg

theorem npBalls_iff : (npBalls H e L).near r f ↔
    ∃ (z : Fin r → H → ℤ) (F : Fin r → H → ℝ), (∀ i x, |z i x| ≤ (2:ℤ)^L) ∧
      (∀ i, NP e L (F i)) ∧ ∀ x, f x = ∑ i, (z i x : ℝ) * F i x := Iff.rfl

theorem npBalls_stable (H : Type) [AddCommGroup H] (e L : ℕ) :
    Short.Lift.Stable (npBalls H e L) := by
  intro c t f hf
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact NPBudget.scale hf _

theorem npBalls_scale (h : (npBalls H e L).near r f) (c : ℝ) :
    (npBalls H e L).near r (c • f) := NPBudget.scale h c

theorem npBalls_weaken (h : (npBalls H e L).near r f) (hL : L ≤ M) :
    (npBalls H e M).near r f := by
  obtain ⟨z,F,hz,hF,he⟩ := npBalls_iff.mp h
  exact ⟨z,F,fun i x => (hz i x).trans (pow_le_pow_right₀ (by norm_num) hL),
    fun i => (hF i).mono hL,he⟩

theorem npBalls_atom (hf : NP e L f) (z : H → ℤ) (hz : ∀ x, |z x| ≤ (2:ℤ)^L) :
    (npBalls H e L).near 1 (fun x => (z x : ℝ) * f x) :=
  ⟨fun _ => z,fun _ => f,fun _ => hz,fun _ => hf,fun _ => by simp⟩

theorem NP.near (h : NP e L f) : (npBalls H e L).near 1 f := by
  simpa only [Int.cast_one,one_mul] using npBalls_atom h (fun _ => 1) (fun _ => by
    rw [abs_one]; exact one_le_pow₀ (by norm_num))

theorem npBalls_sum {ι : Type} {S : Finset ι} {F : ι → H → ℝ}
    (hf : ∀ i ∈ S, (npBalls H e L).near r (F i)) :
    (npBalls H e L).near (S.card*r) (∑ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact (npBalls H e L).zero _
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
    exact (npBalls H e L).triangle (hf _ (mem_insert_self _ _))
      (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

theorem npBalls_combination {ι : Type} [Fintype ι] {F : ι → H → ℝ}
    (hf : ∀ i, (npBalls H e L).near r (F i)) (a : ι → ℚ) :
    (npBalls H e L).near (Fintype.card ι*r) (∑ i, a i • F i) := by
  rw [← Finset.card_univ]
  exact npBalls_sum (fun i _ => npBalls_stable _ _ _ (a i) (hf i))

theorem npBalls_model (h : (npBalls H e L).near r f) (hL : 1 ≤ L) :
    NP (e+1) (r*(L+L)) f := by
  obtain ⟨z,F,hz,hF,he⟩ := npBalls_iff.mp h
  rw [funext he]
  simpa only [Fintype.card_fin] using NP.sum
    (F := fun i x => (z i x : ℝ) * F i x) (fun i => (hF i).integer_mul hL (z i) (hz i))

#print axioms npBalls_stable
#print axioms npBalls_sum
#print axioms npBalls_combination
#print axioms npBalls_model
end Cyclic.Orders.Agreement
end
