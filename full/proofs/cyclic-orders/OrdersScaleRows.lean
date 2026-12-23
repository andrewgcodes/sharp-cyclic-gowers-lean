import OrdersScaleRectangle

/-! Common completions control a whole quadruple of row slopes
in the scaled product, up to a pointwise multiplier. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
open Rectify (Long Admissible)
open Chart (Data marked)
variable [NeZero p] {K C B : ℕ} {Z : ZMod p → Vec r}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {π : E →+ G}
  {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
  {F : ZMod p → Coeff r →+ G} {U : ZMod p → Coeff r → G}
  {L : ℝ} (A : Data n K C Z)

lemma pack_quad (F : ZMod p → Coeff r →+ G) (q : ZMod p × ZMod p × ZMod p) :
    A.pack (alt4 F q) = alt4 (fun s => A.pack (F s)) q := rfl

theorem row_test (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : B+1 ≤ K) (hB' : 1 ≤ B) (hn : 2^n ≤ K)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (h : Row π m P f A.fine A.coarse F U) (hf : Internal π m P f)
    (hl : Long π L) (hL : (B:ℝ)^4*(4*2^(m+4)) ≤ L) (hD : 3*((B:ℝ)^3*2^(m+4)) ≤ L)
    {q : ZMod p × ZMod p × ZMod p} (hp : 1 ≤ (B:ℝ) * pr (points P q)) :
    Admissible (bundle π A.weight) (B^3) ((B:ℝ)^3*2^(m+4))
      (alt4 (fun s => A.pack (F s)) q) := by
  let S := univ.filter (points P q)
  have hm : Fintype.card (ZMod p) ≤ B*S.card := by
    rw [Cube.pr_num,← mul_div_assoc,le_div_iff₀ (Counting.size_pos _),one_mul,
      Counting.size,Counting.num] at hp
    norm_cast at hp
  rw [← pack_quad]
  exact A.packed_test hK hC hr hB hB' hn S hm
    (fun x hx y hy => hs _ _ (mem_filter.mp hx).2.1 _ _ (mem_filter.mp hy).2.1)
    _ (fun x hx y hy => rectangle h hf (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    hl (by positivity) hL hD

#print axioms row_test
end Cyclic.Orders.Joint.Scale
end
