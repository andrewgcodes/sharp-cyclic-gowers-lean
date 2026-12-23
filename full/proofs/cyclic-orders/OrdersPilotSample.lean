import OrdersPilotDifferences

/-! The additional condition on the partner tuple may depend on
the pilot. One tuple of presentations suffices, even if some
sampled labels are equal. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pilot
open Finset Counting
open Cube (pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {H X : Type} [AddCommGroup H] [Fintype H] [Fintype X] [Nonempty X]
  {n k : ℕ}

def limit (n k : ℕ) := k+7+n*2

lemma budget (k : ℕ) : size (Fin k)*eps (k+7) ≤ 1/100 := by
  rw [size,Fintype.card_fin,eps,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul,pow_add]
  have h : (k:ℝ) ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self.le
  linarith

lemma sample (A : H → Prop) [Nonempty (Subtype A)] (ha : eps n ≤ pr A)
    (W : (Fin k → H) → Prop)
    (hw : 99/100 ≤ pr (fun a : Fin k → Subtype A => W (fun i => a i))) :
    1/2 * eps n^(k+1) ≤ pr (fun z : H × (Fin k → H) =>
      A z.1 ∧ (∀ i, A (z.2 i)) ∧ W z.2 ∧
      ∀ i, multiple A (eps (limit n k)) (z.2 i-z.1)) := by
  let Y := Subtype A
  let fail := fun (a b : Y) => ¬multiple A (eps (limit n k)) (b.val-a.val)
  have hf : pr (fun z : Y × Y => fail z.1 z.2) ≤ eps (k+7) := by
    apply le_of_mul_le_mul_right _ (pow_pos ((eps_pos _).trans_le ha) 2)
    have h := low (A:=A) (eps_pos (limit n k)).le
    apply h.trans
    rw [limit,Ordered.eps_add',eps_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (eps_pos _).le ha _) (eps_pos _).le
  have hi (i : Fin k) : pr (fun z : Y × (Fin k → Y) => fail z.1 (z.2 i)) ≤ eps (k+7) := by
    rw [Cube.pr_pair (fun a (b : Fin k → Y) => fail a (b i))]
    simp_rw [Response.marginal]
    rwa [Cube.pr_pair fail] at hf
  have hh := (Cube.pr_union_bound hi).trans (budget k)
  have H := Cube.pr_subtract (Q:=fun z : Y × (Fin k → Y) => ¬∃ i, fail z.1 (z.2 i))
    (hw.trans_eq (Moments.pr_second _ Y).symm) ((Cube.pr_mono (fun _ h => of_not_not h.2)).trans hh)
  refine le_trans ?_ (Response.ambient (N:=A) _)
  apply mul_le_mul _ (pow_le_pow_left₀ (eps_pos _).le ha _) (pow_nonneg (eps_pos _).le _) (Cube.pr_range _).1
  apply le_trans (by norm_num : (1:ℝ)/2 ≤ 99/100 - 1/100)
  apply H.trans
  apply Cube.pr_mono
  exact fun z hz => ⟨z.1.property,fun i => (z.2 i).property,hz.1,fun i =>
    of_not_not fun e => hz.2 ⟨i,e⟩⟩

#print axioms sample
end Cyclic.Orders.Joint.Pilot
end
