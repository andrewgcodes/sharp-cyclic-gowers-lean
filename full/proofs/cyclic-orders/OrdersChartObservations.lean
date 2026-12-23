import OrdersChartImage

/-! One common scalar is recovered from a frequent test of
the coarse-referenced displacement. The density threshold
is allowed to depend on the per-value order bound. -/
noncomputable section
namespace Cyclic.Orders.Joint.Chart
open Finset NearFour
open NearFour.ShortGrid (col stride radius stride_pos stride_upper combine Coeff graph)
open Sharp (eps)
open Rectify (Within inner)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n K C B : ℕ} {b : Fin r → Vec r}
open NearFour.Metric (Close)
open Cube (pr)
open Cyclic.Orders.Joint.Scale (columns evaluate bundle)
open Rectify (Long Admissible)
variable [NeZero p] {Z : ZMod p → Vec r}
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ} {D : ZMod p → Prop}
    {M : ℕ}

namespace Data
variable (A : Data n K C Z)

theorem product_test (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : B+1 ≤ K) (hB' : 1 ≤ B) (hn : 2^n ≤ K)
    (hs : marked Z n D) (ref : Coeff r → ZMod p)
    (h : Long π L) (hR : 0 ≤ R) (hL : (B:ℝ)^4*(4*(R+R)) ≤ L)
    (hD : 3*((B:ℝ)^3*(R+R)) ≤ L)
    (g : Fin r → G) (hg : g ∈ A.projector.range)
    (ho : 1 ≤ (B:ℝ)*pr (fun i => D i ∧ Close π R (A.read ref i g))) :
    Admissible (bundle π A.weight) (B^3) ((B:ℝ)^3*(R+R)) g := by
  let S := univ.filter (fun i => D i ∧ Close π R (A.read ref i g))
  have hm : Fintype.card (ZMod p) ≤ B*S.card := by
    rw [Cube.pr_num,← mul_div_assoc,le_div_iff₀ (Counting.size_pos _),one_mul,
      Counting.size,Counting.num] at ho
    norm_cast at ho
    convert ho using 3
    ext i
    simp [S]
  have H := A.packed_test hK hC hr hB hB' hn S hm
    (fun x hx y hy => hs _ (mem_filter.mp hx).2.1 _ (mem_filter.mp hy).2.1)
    (Gradient.model g) (fun x hx y hy he => by
      rw [A.observed ref g _ _ he]
      exact Rectify.sub (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2)
    h (add_nonneg hR hR) hL hD
  change Admissible _ _ _ (A.trimVec g) at H
  rwa [A.fixed hg] at H

theorem detects (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : B+1 ≤ K) (hB' : 1 ≤ B) (hn : 2^n ≤ K)
    (hs : marked Z n D) (ref : Coeff r → ZMod p)
    (h : Long π L) (hR : 0 ≤ R) (hL : (B:ℝ)^4*(4*(R+R)) ≤ L)
    (hD : 3*((B:ℝ)^3*(R+R)) ≤ L) (hM : 1 ≤ M) :
    Comparison.Detects π (bundle π A.weight) M ((B^3)*M)
      R ((B:ℝ)^3*(R+R)) ((M:ℝ)/B) D (A.read ref) A.projector.range := by
  intro g hg hmass
  obtain ⟨m,hm,hb,hh⟩ := Cells.single hM D (fun i => A.read ref i g) hmass
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr hB'
  have hp' : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have he : 1 ≤ (B:ℝ)*pr (fun i => D i ∧ Close π R (A.read ref i (m • g))) := by
    simp_rw [map_nsmul]
    rw [div_le_iff₀ hp] at hh
    apply le_of_mul_le_mul_left _ hp'
    rw [mul_one,mul_comm (B:ℝ),← mul_assoc]
    exact hh
  obtain ⟨q,hq,hq',hx⟩ := A.product_test hK hC hr hB hB' hn hs ref h hR hL hD
    _ ((A.projector (G:=G)).range.nsmul_mem hg m) he
  exact ⟨q*m,Nat.mul_pos hq hm,Nat.mul_le_mul hq' hb,by rwa [mul_smul]⟩

#print axioms detects
end Data
end Cyclic.Orders.Joint.Chart
end
