import OrdersRectReverseRows
import OrdersCoordVariableRow

/-! The frozen signed variable summands have strictly lower weight.
They can be subtracted after applying the pattern theorem, at cost one
per vertex. They will be used unchanged on the retained cubes. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Reverse
open Finset Variable Propagate
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {k d h j L M : ℕ} {H : Type} [AddCommGroup H]

def terms (f : Word k → H → ℝ) (w : Word k) := ((-1:ℝ)^w.card) • f w
def total (P : Fin d → H → ℝ) (z : Word k → Fin d → ℤ) (f : Word k → H → ℝ) :=
  fun w => read P (z w) + terms f w

lemma total_np (hj : j < h) (hd : d ≤ L) {P : Fin d → H → ℝ} (hp : ∀ i, NP h L (P i))
    (z : Word k → Fin d → ℤ) {f : Word k → H → ℝ} (hf : ∀ w, NP j L (f w))
    (w : Word k) : NP h (L*L+L) (total P z f w) := by
  have hu : NP h (L*L) (read P (z w)) := by
    have h' := NP.combination hp (fun i => (z w i:ℝ))
    rw [Fintype.card_fin] at h'
    exact h'.mono (Nat.mul_le_mul_right _ hd)
  exact hu.add (((hf w).degree hj.le).smul _)

lemma terms_near (hj : j < h) {f : Word k → H → ℝ} (hf : ∀ w, NP j L (f w))
    (u : Word k) : (npBalls H (h-1) L).near (2^k) (row (terms f) u) := by
  have h (w : Word k) (_ : w ∈ univ) : (npBalls H (h-1) L).near 1
      (if u ⊆ w then terms f w else 0) := by
    split
    · exact (((hf w).degree (by omega : j ≤ h-1)).smul _).near
    · exact (npBalls _ _ _).zero _
  simpa only [row,card_univ,Fintype.card_finset,Fintype.card_fin,mul_one] using
    npBalls_sum (F := fun w => if u ⊆ w then terms f w else 0) h

omit [AddCommGroup H] in
lemma row_sub (P : Fin d → H → ℝ) (z : Word k → Fin d → ℤ) (f : Word k → H → ℝ)
    (u : Word k) : row (total P z f) u - row (terms f) u = read P (row z u) := by
  rw [← row_read P z u]
  unfold row
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  by_cases hw : u ⊆ w <;> simp [hw,total]

theorem weak (k h j a b s : ℕ) (hj : j < h) (he : Exact (h-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ B : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      B ≤ p → ∀ {d : ℕ}, d ≤ L →
      ∀ P : Fin d → Domain p a b → ℝ, (∀ i, NP h L (P i)) →
      ∀ (z : Word k → Fin d → ℤ) (f : Word k → Domain p a b → ℝ), (∀ w, NP j L (f w)) →
      eps (L^s) ≤ Cube.pr (ReverseEq P z f) →
      ∀ u : Word k, u.card ≤ h →
        (npBalls _ (h-1) (L^C)).near (L^C) (read P (row z u)) := by
  obtain ⟨c,hc,hpattern⟩ := row_pattern k h a b (by omega) he
  obtain ⟨C,hC,hbound⟩ := ((((Rate.self.mul Rate.self).add Rate.self).add
    (Rate.self.pow s)).pow c).add (Rate.const (2^k))
  refine ⟨C,hC,?_⟩
  intro L hL
  let m := L*L + L + L^s
  have hl : L ≤ m := by unfold m; omega
  have hm : m^c + 2^k ≤ L^C := hbound _ hL
  have ht : m ≤ m^c := le_pow hc
  obtain ⟨B,hB⟩ := hpattern m (hL.trans hl)
  refine ⟨B,?_⟩
  intro p _ hlarge d hd P hp z f hf hprob u hu
  have hnp (w) : NP h m (total P z f w) :=
    (total_np hj hd hp z hf w).mono (Nat.le_add_right _ _)
  have hmass : eps m ≤ Cube.pr (fun c => eval (total P z f) c = 0) :=
    (eps_le (Nat.le_add_left _ _)).trans hprob
  have h₁ := hB hlarge _ hnp hmass u hu
  have h₂ := npBalls_weaken (terms_near hj hf u) (hl.trans ht)
  have h₃ := (npBalls _ _ _).minus h₁ h₂
  rw [row_sub] at h₃
  exact (npBalls _ _ _).mono hm (npBalls_weaken h₃ ((Nat.le_add_right _ _).trans hm))

#print axioms weak
end Cyclic.Orders.Agreement.Reverse
end
