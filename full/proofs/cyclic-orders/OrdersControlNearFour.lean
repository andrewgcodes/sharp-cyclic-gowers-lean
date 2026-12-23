import OrdersControlNearFourBlock
import OrdersControlNearFourMetric
import OrdersApexNearFour

/-! One-clock suspension of synchronized sparse patterns. Both heights
are one, and a single least-period orbit works across all readouts. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Nil
open scoped Classical BigOperators
set_option autoImplicit false

theorem pattern_pull_uniform :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (P : Pattern ι) (m : ℕ) [NeZero m], (∃ i, P.wt i < 3) →
      ∀ {B : ℝ}, 2 ≤ B → (Fintype.card ι : ℝ) ≤ B → (P.dim m : ℝ) ≤ B →
        ∃ D ≤ 16*(Fintype.card ι + P.dim m), ∃ J : Model D,
          J.step = 3 ∧ J.Rationality 1 ∧ J.PresentationHeight 1 ∧
          UniformBlock (P.model m) J B (B^C) := by
  obtain ⟨e,he,h⟩ := Clock.budget
  have hp : 1 ≤ Clock.power := Nat.le_add_right _ _
  refine ⟨e*Clock.power,Nat.mul_pos he hp,?_⟩
  intro ι _ _ P m _ hw B hb hi hd
  have hB : B ≤ B^e := le_self_pow₀ (by linarith) (by omega)
  obtain ⟨h₁,h₂⟩ := (Clock.raised P).heights m
  refine ⟨_,Clock.dim_bound P m,_,(Clock.raised P).step m,h₁,h₂,?_⟩
  rw [pow_mul]
  exact (h P m hb hi hd).block hw (by linarith) hB

theorem pattern_pull :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (P : Pattern ι) (m : ℕ) [NeZero m], (∃ i, P.wt i < 3) →
      ∀ {B : ℝ}, 2 ≤ B → (Fintype.card ι : ℝ) ≤ B → (P.dim m : ℝ) ≤ B →
        ∃ D ≤ 16*(Fintype.card ι + P.dim m), ∃ J : Model D,
          J.step = 3 ∧ J.Rationality 1 ∧ J.PresentationHeight 1 ∧
          ∀ {N p : ℕ} [NeZero N] [NeZero p] {u : ZMod p → Vec (P.dim m)},
          (P.model m).Polynomial u → ∀ {F}, (P.model m).Decoder 1 B F →
            ∀ (t : ZMod N) (q : Fin (Gowers.copies N p)), ∃ g F',
              J.Linear N g ∧ (∀ l, 0 < l → l < N → ¬integral (J.pow g l)) ∧
              J.Decoder 1 (B^C) F' ∧
              ∀ x, F' (J.orbit g x) = Gowers.pullTest t q.val (fun y => F (u y)) x := by
  obtain ⟨C,hC,h⟩ := pattern_pull_uniform
  refine ⟨C,hC,?_⟩
  intro ι _ _ P m _ hw B hb hi hd
  obtain ⟨D,hD,J,hs,hr,hp,hb'⟩ := h P m hw hb hi hd
  refine ⟨D,hD,J,hs,hr,hp,?_⟩
  intro N p _ _ u hu F hF t q
  obtain ⟨g,hg,hl,hread⟩ := hb' hu t q
  obtain ⟨F',hF',he⟩ := hread hF
  exact ⟨g,F',hg,hl,hF',he⟩

#print axioms pattern_pull_uniform
#print axioms pattern_pull
#print axioms BlockReads.metric
#print axioms BlockReads.cutoff
end Cyclic.Orders.NearFour
end
