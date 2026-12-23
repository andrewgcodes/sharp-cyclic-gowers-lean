import OrdersWindowUniversal
import OrdersLayersNearFourVariance

/-! Each coordinate is sampled along an independent affine
progression. Two positions give independent uniform triples whenever
their three pairs of indices are distinct. -/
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
abbrev Mesh (m : ℕ) := Fin 3 → Fin m
variable {p m : ℕ} [Fact (Nat.Prime p)] [NeZero m]

def draw (z : Corners.Triple p × Corners.Triple p) (i : Mesh m) : Corners.Triple p :=
  fun j => site (z.1 j,z.2 j) (i j)

omit [NeZero m] in
lemma uniform (D : Corners.Triple p → Prop) (i : Mesh m) :
    pr (fun z => D (draw z i)) = pr D := by
  rw [pr_pair_rev (fun a b : Corners.Triple p => D (draw (a,b) i))]
  have h (b : Corners.Triple p) : pr (fun a => D (draw (a,b) i)) = pr D :=
    Cube.pr_shift D (fun j => (i j).val * b j)
  simp only [h,Law.avg_const]

omit [NeZero m] in
lemma independent (hm : m ≤ p) (D : Corners.Triple p → Prop) (i j : Mesh m)
    (h : ∀ a, i a ≠ j a) :
    pr (fun z => D (draw z i) ∧ D (draw z j)) = pr D ^ 2 := by
  let T := fun z : Corners.Triple p × Corners.Triple p => (draw z i,draw z j)
  have hi : Function.Injective T := by
    intro z w he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    have hh (a) : (z.1 a,z.2 a) = (w.1 a,w.2 a) :=
      NearFour.Sweep.pair_inj hm (i a) (j a) (h a) (Prod.ext (congrFun hx a) (congrFun hy a))
    exact Prod.ext (funext fun a => congrArg Prod.fst (hh a))
      (funext fun a => congrArg Prod.snd (hh a))
  let e := Equiv.ofBijective T (Finite.injective_iff_bijective.mp hi)
  exact (Cube.pr_equiv e (fun y => D y.1 ∧ D y.2)).trans (square D)

#print axioms uniform
#print axioms independent
end Cyclic.Orders.Joint.Window
end
