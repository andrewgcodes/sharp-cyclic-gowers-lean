import OrdersCoordVariableFaces
import OrdersCoordVariableRow

/-! A frequent identity on a single split forces all three
support comparisons, with no exceptional supports. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Variable
open Finset Cube Propagate
open Moments (grow tail)
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {k j L e M : ℕ} {H : Type} [AddCommGroup H]

def splitIso (H : Type) (k : ℕ) : (Params k H × H) ≃ Params (k+1) H where
  toFun z := (Fin.cons z.2 z.1.1,z.1.2)
  invFun c := ((Fin.tail c.1,c.2),c.1 0)
  left_inv z := by simp
  right_inv c := by simp

lemma joint_np {A P Q : Word k → H → ℝ} (i : Fin k)
    (hA : ∀ w, NP j L (A w)) (hP : ∀ w, NP j L (P w)) (hQ : ∀ w, NP j L (Q w))
    (v : Word (k+1)) : NP j (2^k*L+2^k*L+2^k*L) (joint i A P Q v) :=
  ((push_np (growKey i) hA v).sub (push_np liftSet hP v)).sub (push_np (tailKey i) hQ v)

lemma split_mono {i : Fin k} {A P Q : Word k → H → ℝ} {u : Word k}
    (h : Split (npBalls H e L) L i A P Q u) (hl : L ≤ M) :
    Split (npBalls H e M) M i A P Q u := by
  by_cases hi : i ∈ u <;> simp only [Split,hi,if_true,if_false] at h ⊢
  · exact ⟨near_mono h.1 hl,near_mono h.2 hl⟩
  exact near_mono h hl

theorem split_pattern (k j a b : ℕ) (hj : 1 ≤ j) (he : Exact (j-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ R : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      R ≤ p → ∀ i : Fin k, ∀ (A P Q : Word k → Domain p a b → ℝ),
      (∀ w, NP j L (A w)) → (∀ w, NP j L (P w)) → (∀ w, NP j L (Q w)) →
      eps L ≤ pr (fun z : Params k (Domain p a b) × Domain p a b =>
        eval A (grow i z.1 z.2) = eval P z.1 + eval Q (tail i z.1 z.2)) →
      ∀ u : Word k, u.card ≤ j → Split (npBalls _ (j-1) (L^C)) (L^C) i A P Q u := by
  obtain ⟨r,hr,h⟩ := row_pattern (k+1) j a b hj he
  have t := (Rate.const (2^k)).mul Rate.self
  obtain ⟨C,hC,hsize⟩ := ((t.add t).add t).pow r
  refine ⟨C,hC,?_⟩
  intro L hL
  have hle : L ≤ 2^k*L + 2^k*L + 2^k*L :=
    (Nat.le_mul_of_pos_left L (by positivity : 0 < 2^k)).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨R,hR⟩ := h _ (hL.trans hle)
  refine ⟨R,?_⟩
  intro p inst hp i A P Q hA hP hQ hpr
  apply joint_split
  intro v hv
  refine near_mono (hR hp _ (joint_np i hA hP hQ) ?_ v hv) (hsize L hL)
  rw [← Moments.pr_iso (splitIso (Domain p a b) k)]
  refine (eps_le hle).trans (hpr.trans (pr_mono ?_))
  intro z hz
  change eval _ (Fin.cons z.2 z.1.1,z.1.2) = 0
  rw [joint_eval,hz,add_sub_cancel_left,sub_self]

#print axioms split_pattern
end Cyclic.Orders.Agreement.Variable
