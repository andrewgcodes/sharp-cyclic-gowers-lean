import OrdersCoordVariableIndex
import OrdersCoordPattern
import OrdersShortAgreement

/-! Append a base coordinate to transfer a positive-density identity
on affine cubes to the zero-one linear forms of the pattern test. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Variable
open Finset Cube Propagate
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j e L M : ℕ}

def withBase (w : Word k) : Word (k+1) := insert 0 (liftSet w)

def flatten (H : Type) (k : ℕ) : Params k H ≃ (Fin (k+1) → H) :=
  (Equiv.prodComm ..).trans (Fin.consEquiv (fun _ => H))

lemma base_eval (A : Word k → H → ℝ) (c : Params k H) :
    (∑ v, push withBase A v (∑ i ∈ v, flatten H k c i)) = eval A c := by
  rw [push_sum withBase A (fun v => ∑ i ∈ v, flatten H k c i)]
  apply sum_congr rfl
  intro w _
  apply congrArg (A w)
  have h := add_slot w (c.1,(0:H)) c.2
  simpa only [Moments.slot_eq,zero_add] using! h

omit [AddCommGroup H] in
lemma base_row (A : Word k → H → ℝ) (u : Word k) (τ : Fin j → Fin (k+1))
    (h : ∀ w : Word k, (∀ i, τ i ∈ withBase w) ↔ u ⊆ w) (x : H) :
    (∑ v : Word (k+1), if ∀ i, τ i ∈ v then push withBase A v x else 0) = row A u x := by
  have ht := congrFun (push_select withBase A (fun v => ∀ i, τ i ∈ v)) x
  simpa only [Finset.sum_apply,ite_apply,Pi.zero_apply,h,row_apply] using ht

lemma near_mono {f : H → ℝ} (h : (npBalls H e L).near L f) (he : L ≤ M) :
    (npBalls H e M).near M f :=
  (npBalls H e M).mono he (npBalls_weaken h he)

lemma near_pow {B : ℕ} {f : H → ℝ} (hb : 2 ≤ B)
    {F : Finset (H → ℝ)} (hF : Dict e B F) (hf : ∀ x, N e B F {x} (f x))
    (h : B^(2*e+1) ≤ M) : (npBalls H e M).near M f := by
  have hle : B ≤ M := (le_pow (by omega : 1 ≤ 2*e+1)).trans h
  exact (npBalls H e M).mono h (npBalls_weaken (npBalls_of_single_pow hb hF hf) hle)

theorem row_pattern (k j a b : ℕ) (hj : 1 ≤ j) (he : Exact (j-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      R ≤ p → ∀ A : Word k → Domain p a b → ℝ, (∀ w, NP j L (A w)) →
      eps L ≤ pr (fun c => eval A c = 0) →
      ∀ u : Word k, u.card ≤ j → (npBalls _ (j-1) (L^C)).near (L^C) (row A u) := by
  obtain ⟨r,hr,H⟩ := single_pattern j (k+1) a b hj he (propagation_all _ _)
  obtain ⟨C,hC,hsize⟩ := (((Rate.const (2^k)).mul Rate.self).pow r).pow (2*(j-1)+1)
  refine ⟨C,hC,?_⟩
  intro L hL
  have hle : L ≤ 2^k*L := Nat.le_mul_of_pos_left L (by positivity)
  obtain ⟨R,hR⟩ := H _ (hL.trans hle)
  refine ⟨R,?_⟩
  intro p inst hp A hA hpr u hu
  obtain ⟨τ,hτ⟩ := select_axes u hu
  have hq : eps (2^k*L) ≤ pr (fun y : Fin (k+1) → Domain p a b =>
      (∑ v : Word (k+1), push withBase A v (∑ i ∈ v, y i)) = 0) := by
    rw [← Moments.pr_iso (flatten (Domain p a b) k)]
    simp only [base_eval]
    exact (eps_le hle).trans hpr
  obtain ⟨F,hF,hf⟩ := hR hp _ (push_np withBase hA) hq τ
  refine near_pow ((hL.trans hle).trans (le_pow hr)) hF (fun x => ?_) (hsize L hL)
  rw [← base_row A u τ hτ x]
  exact hf x

#print axioms row_pattern
end Cyclic.Orders.Agreement.Variable
