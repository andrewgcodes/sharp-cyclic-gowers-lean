import OrdersPromoteUpperSample
import OrdersPromoteUpperPerm
import OrdersPromoteUpperSplit

/-! A single signed cochain on genuine upper faces, uniformly in the
finite abelian group, the moment alphabet and the cost radius. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Moments Cube
open scoped Classical
set_option autoImplicit false

namespace Upper
variable {k j D : ℕ} {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
  {η : ℝ} {B : Balls V} {a : Word k → Params k H → V}

theorem extract (hj : j ≤ k) (hη : 0 ≤ η) (ha : MetricLaws B D a j η) :
    ∃ R : Params (k-j) H → V, UpperResult B ((1+j+j+j)*D) a j (((1+j+j+j:ℕ):ℝ)*η) R := by
  obtain ⟨u,_,hu⟩ := exists_subset_card_eq
    (show j ≤ (univ : Word k).card by simpa using hj)
  obtain ⟨r,hsrc,hr⟩ := representative ha u hu
  let R := fun x => sign u • r x
  have hsign {m : ℕ} {x : V} (hx : B.near m x) : B.near m (sign u • x) :=
    (Repair.budget B).sign hx _
  refine ⟨R,⟨u,hu,?_⟩,?_,?_,?_⟩
  · intro y
    obtain ⟨c,hc⟩ := hsrc y
    exact ⟨c,congrArg (sign u • ·) hc⟩
  · intro i
    refine (pr_mono ?_).trans ((split_bound ha u hu hr i).trans_eq ?_)
    · intro z hn he
      apply hn
      simp only [R,← smul_sub,add_mul,one_mul]
      exact hsign he
    push_cast;ring
  · intro σ
    refine (pr_mono ?_).trans ((order_bound ha u hu hr σ).trans ?_)
    · intro c hn he
      apply hn
      simp only [R,← smul_sub,add_mul,one_mul]
      exact B.mono (Nat.le_add_right _ _) (hsign he)
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hη]
  intro v hv
  refine (pr_mono ?_).trans ((transport ha u hu hr v hv (Equiv.refl _)).trans ?_)
  · intro c hn he
    apply hn
    have hsg : sign v = sign u := by rw [sign,sign,hv,hu]
    simp only [R,hsg,sign_sign,add_mul,one_mul]
    exact B.mono ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) he
  push_cast
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hη]

end Upper

theorem upper_cochain (k j : ℕ) (hj : j ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
      [Module ℚ V] (B : Balls V), Short.Lift.Stable B → ∀ {D : ℕ} {η : ℝ},
      0 ≤ η → ∀ a : Word k → Params k H → V, MetricLaws B D a j η →
        ∃ R : Params (k-j) H → V, UpperResult B (C*D) a j (C*η) R := by
  refine ⟨1+j+j+j,by omega,?_⟩
  intro H V _ _ _ _ B _ D η hη a ha
  exact Upper.extract hj hη ha

#print axioms Upper.extract
#print axioms upper_cochain
end Cyclic.Orders.Agreement
end
