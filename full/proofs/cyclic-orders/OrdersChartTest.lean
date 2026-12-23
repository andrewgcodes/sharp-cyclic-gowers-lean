import OrdersChartTrim
import OrdersRectifyUniform

/-! A dense set on which equal-tag differences test a given
slope yields a simultaneous multiplier on all fine axes.
The per-direction hit gaps are allowed to vary. -/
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
variable [NeZero p] {Z : ZMod p → Vec r}
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
    {π : E →+ G} {R L : ℝ}
namespace Data
variable (A : Data n K C Z)

omit [NormedSpace ℝ E] in
theorem at_step (hK : 2 ≤ K) (hC : K^7 ≤ C) (hr : 1000*r ≤ K)
    (hB : B+1 ≤ K) (hn : 2^n ≤ K)
    (S : Finset (ZMod p)) (hS : Fintype.card (ZMod p) ≤ B*S.card)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ v, Realizes Z (x-y) v → ‖v‖ ≤ eps n → Z x-Z y=v)
    (g : Coeff r →+ G) (hg : ∀ x ∈ S, ∀ y ∈ S, A.coarse x = A.coarse y →
      Close π R (g (A.fine x) - g (A.fine y)))
    (u : Coeff r) (hu : Within (shifts K C A.axis) u) :
    Rectify.Admissible π B R (g (A.trim u)) := by
  let f := fun i : Fin (B+1) => i.val • A.clock u
  obtain ⟨z,i,j,hij,hi,hj⟩ := ShortGrid.two_hits hS f
  let m := j.val-i.val
  have hm : 1 ≤ m := Nat.sub_pos_of_lt hij
  have hb : m ≤ B := by unfold m;omega
  have hd : z+f j-(z+f i) = m • A.clock u := by
    rw [add_sub_add_left_eq_sub]
    unfold f m
    rw [← natCast_zsmul,← natCast_zsmul,← natCast_zsmul,Nat.cast_sub hij.le,sub_smul]
  have he : Z (z+f j) - Z (z+f i) = A.vec (m • u) := by
    rw [map_nsmul]
    apply hs _ hj _ hi _ _ (Chart.small hK hC hr hB A.pos hn hu (hb.trans (by omega)))
    apply ShortGrid.realize (A.graph_lift _)
    rw [hd]
    exact (graph A.χ).nsmul_mem (graph_col C A.step u) m
  obtain ⟨hc,hf⟩ := A.secant he
  have hh := hg _ hj _ hi hc
  rw [← map_sub,hf,map_nsmul,map_nsmul] at hh
  exact ⟨m,hm,hb,hh⟩

#print axioms at_step
end Data
end Cyclic.Orders.Joint.Chart
end
