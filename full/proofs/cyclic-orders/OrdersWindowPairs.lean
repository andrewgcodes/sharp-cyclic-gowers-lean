import OrdersWindowAffine

/-! Only pairs sharing at least one coordinate index
are charged as exceptional. Their mass is bounded on the full
sampling mesh, before any accepted-label restriction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



open NearFour.Sweep (site)
variable {p m : ℕ} [Fact (Nat.Prime p)] [NeZero m]

lemma single (i : Fin m) : pr (fun j => i = j) = 1/(m:ℝ) := by
  rw [Cube.pr_num,Counting.num_sum]
  rw [sum_eq_single i]
  · simp [size]
  · intro j _ hj
    simp [Ne.symm hj]
  simp

lemma coincide (a : Fin 3) :
    pr (fun z : Mesh m × Mesh m => z.1 a = z.2 a) = 1/(m:ℝ) := by
  rw [pr_pair (fun i j : Mesh m => i a = j a)]
  have hi (i : Mesh m) : pr (fun j : Mesh m => i a = j a) = 1/(m:ℝ) :=
    (Response.marginal a (fun x => i a = x)).trans (single _)
  simp only [hi,Law.avg_const]

theorem trial (hm : m ≤ p) :
    Trial (draw (p:=p) (m:=m)) (3/m) := by
  refine ⟨uniform,(fun z => ∃ a, z.1 a = z.2 a),?_,?_⟩
  · apply (Cube.pr_union_bound (P:=fun a (z : Mesh m × Mesh m) => z.1 a = z.2 a)
      (fun a => (coincide a).le)).trans
    simp [size,div_eq_mul_inv]
  intro D i j h
  exact independent hm D i j (fun a he => h ⟨a,he⟩)

#print axioms trial
end Cyclic.Orders.Joint.Window
end
