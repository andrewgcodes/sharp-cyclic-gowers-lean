import OrdersResponseNeighbors
import OrdersMomentsSampling

/-! The capacity event concerns the partners alone and can be
chosen after the neighbourhood. The central point is independent
of the entire partner tuple. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
open Counting
variable {X : Type} [Fintype X] [Nonempty X] {k : ℕ}

lemma marginal (i : Fin k) (P : X → Prop) :
    pr (fun a : Fin k → X => P (a i)) = pr P := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [← Ordered.pr_bij (Fin.insertNthEquiv (fun _ => X) i)]
    change pr (fun z : X × (Fin k → X) => P (i.insertNth (α:=fun _ => X) z.1 z.2 i)) = _
    simp only [Fin.insertNth_apply_same]
    exact Cube.pr_pad _ _

lemma sub_pr {N : X → Prop} [Nonempty (Subtype N)] (f : X → Prop) :
    pr (fun x : Subtype N => f x) * pr N ≤ pr (fun x => N x ∧ f x) := by
  have hn := num_inj (P:=fun x : Subtype N => f x) (Q:=fun x => N x ∧ f x)
    Subtype.val (fun x h => ⟨x.property,h⟩) (fun _ _ _ _ h => Subtype.ext h)
  rw [Cube.pr_num,Cube.pr_num,Cube.pr_num,div_mul_div_comm]
  have hpos := size_pos (Subtype N)
  rw [← Balls.subsize N]
  rw [mul_comm (size (Subtype N)) (size X),mul_div_mul_right _ _ hpos.ne']
  exact div_le_div_of_nonneg_right hn (size_pos X).le

variable {H : Type} [AddCommGroup H] [Fintype H] {n : ℕ}

def small (n k : ℕ) := eps (64*n+2) / (200*((k:ℝ)+1))

def partners (D : Point H → Prop) (n k : ℕ) (a b : Point H) : Prop :=
  eps (64*n+2) * small n k ≤ pr (Counting.common (eligible D (64*n+1)) a b)

lemma small_pos (n k : ℕ) : 0 < small n k :=
  div_pos (eps_pos _) (by positivity)

theorem sample (k : ℕ) {D : Point H → Prop} (h : eps n ≤ pr D) :
    ∃ N : Point H → Prop, ∃ _ : Nonempty (Subtype N),
      eps (64*n+2) ≤ pr N ∧ (∀ x, N x → D x) ∧
      ∀ W : (Fin k → Subtype N) → Prop, 9/10 ≤ pr W →
        1/2 ≤ pr (fun z : Subtype N × (Fin k → Subtype N) =>
          W z.2 ∧ ∀ i, partners D n k z.1 (z.2 i)) := by
  obtain ⟨N,hN,hD,ht⟩ := neighborhood h (small_pos n k)
  obtain ⟨u,hu⟩ := Cube.pr_exists ((eps_pos _).trans_le hN)
  let _ : Nonempty (Subtype N) := ⟨⟨u,hu⟩⟩
  refine ⟨N,inferInstance,hN,hD,?_⟩
  intro W hw
  let Y := Subtype N
  let B := fun a b : Y => ¬ partners D n k a b
  let c := 1/(200*((k:ℝ)+1))
  have hbad (a : Y) : pr (B a) ≤ c := by
    apply le_of_mul_le_mul_right _ ((eps_pos _).trans_le hN)
    have he : small n k ≤ c*pr N := by
      rw [show small n k = c*eps (64*n+2) by unfold small c;ring]
      exact mul_le_mul_of_nonneg_left hN (by unfold c;positivity)
    let f := fun b => Cube.bad (eligible D (64*n+1)) (eps (64*n+2)*small n k) a.val b
    have hb : ∀ b : Y, B a b → f b := by
      intro b h'
      exact not_le.mp (mt (Cube.le_pr _ _).mpr h')
    exact (mul_le_mul_of_nonneg_right (Cube.pr_mono hb) (Cube.pr_range _).1).trans
      ((sub_pr (N:=N) f).trans ((ht _ a.property).trans he))
  let fail := fun i (z : Y × (Fin k → Y)) => B z.1 (z.2 i)
  have hfail (i) : pr (fail i) ≤ c := by
    rw [show pr (fail i) = (Law.unif Y).avg (fun a => pr (fun z : Fin k → Y => B a (z i))) from
      Cube.pr_pair (fun a (z : Fin k → Y) => B a (z i))]
    exact (Law.unif Y).avg_of_le fun a _ => (marginal i (B a)).le.trans (hbad a)
  have hk : size (Fin k)*c ≤ 1/200 := by
    unfold size c
    rw [Fintype.card_fin,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hU := (Cube.pr_union_bound hfail).trans hk
  have hW := hw.trans_eq (Moments.pr_second W Y).symm
  let Good := fun z : Y × (Fin k → Y) => W z.2 ∧ ∀ i, partners D n k z.1 (z.2 i)
  have hab : pr (fun z : Y × (Fin k → Y) => W z.2) ≤ pr Good + 1/200 := by
    apply le_trans _ ((Cube.union_bound Good (fun z => ∃ i, fail i z)).trans
      (add_le_add le_rfl hU))
    apply Cube.pr_mono
    intro z hz
    by_cases hg : ∀ i, partners D n k z.1 (z.2 i)
    · exact Or.inl ⟨hz,hg⟩
    exact Or.inr (not_forall.mp hg)
  change 1/2 ≤ pr Good
  linarith

#print axioms sample
end Cyclic.Orders.Joint.Response
end
