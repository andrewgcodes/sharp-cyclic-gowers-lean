import OrdersChartBox

/-! A stable marked set supports every candidate whose endpoints
occur on the row. The same displacements and cutoff work on
every row, regardless of the measured function. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open Catalogue (Grid)
variable [NeZero p] {χ : Fin r → ZMod p} {Z : ZMod p → Vec r} {g : Fin r → ZMod p}
  {I : Type} {D : I → Prop} {P : I → ZMod p → Prop}

def walk (C : ℕ) (b : Fin r → Vec r) (g : Fin r → ZMod p) (i : Fin r) :=
  if ‖b i‖ ≤ radius C then g i else 0

omit [NeZero p] in
theorem graph_col (C : ℕ) (hg : ∀ i, (g i,b i) ∈ graph χ) (x : Coeff r) :
    (combine (walk C b g) x, combine (fun i => col C (b i)) x) ∈ graph χ := by
  apply ShortGrid.combine_mem
  intro i
  by_cases h : ‖b i‖ ≤ radius C
  · simpa only [walk,col,if_pos h] using hg i
  rw [walk,col,if_neg h,if_neg h]
  exact (graph χ).zero_mem

theorem grid (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K) (hB : B+1 ≤ K)
    (hp : ∀ i, 0 < ‖b i‖) (hn : 2^n ≤ K) (hg : ∀ i, (g i,b i) ∈ graph χ)
    (hz : ∀ x, (x,Z x) ∈ graph χ)
    (hs : ∀ i, D i → ∀ x, P i x → ∀ y, P i y → ∀ v, Realizes Z (x-y) v →
      ‖v‖ ≤ eps n → Z x - Z y = v) :
    Grid B D P Z (Within (shifts K C b)) (combine (fun i => col C (b i)))
      (combine (walk C b g)) := by
  intro x hx i hi q hq
  refine hs i hi _ hq.2 _ hq.1 _ (ShortGrid.realize (hz _) ?_) (small hK hC hr hB hp hn hx q.bound)
  rw [Catalogue.Pair.stop,add_sub_cancel_left]
  exact (graph χ).nsmul_mem (graph_col C hg x) q.m

#print axioms grid
end Cyclic.Orders.Joint.Chart
end
