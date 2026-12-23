import OrdersWindowFifth
import OrdersCoefficientsFit
import OrdersCoefficientsExactFourCover

/-! The retained small table has every internal line
discrepancy in a common integer progression. Rectangles certify the
hereditary energy required by the ordered extension. -/
noncomputable section
namespace Cyclic.Orders.Joint.Total
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n m d b k l : ℕ} [NeZero p]
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]



lemma abundant (S : H → Prop) (hp : eps n ≤ pr S) :
    eps (4*n) ≤ pr (fun z : H × H × H => S z.1 ∧ S z.2.1 ∧ S z.2.2 ∧ S (z.1+z.2.1-z.2.2)) := by
  apply Return.rectangles (fun a b => S (a-b))
  · rw [pr_pair_rev (fun a b => S (a-b))]
    have h (x) : pr (fun a => S (a-x)) = pr S := Cube.pr_shift_sub S x
    simp only [h,Law.avg_const]
    exact hp
  intro a b u v h₁ h₂ h₃ h₄
  exact ⟨h₁,h₄,h₂,(show a-u+(b-v)-(b-u) = a-v by abel).symm ▸ h₃⟩

theorem hereditary (A : Corners.Triple p → Prop) (q : Corners.Triple p → V)
    (P : Fin d → V) (h : Window.Lines A q (IBox b P)) :
    Coefficients.lines n ((boxBalls b P).near 1) A q := by
  intro i e he l _ S hS hp
  apply (eps_le (show 4*l ≤ 8*l by omega)).trans
  apply (abundant S hp).trans
  apply pr_mono
  rintro ⟨a,c,u⟩ ⟨ha,hc,hu,hv⟩
  refine ⟨ha,hc,hu,hv,?_⟩
  have hq := h i _ _ _ _ (hS a ha) (hS c hc) (hS u hu) (hS (a+c-u) hv)
    (fun j hj => by simp only [he.2 j hj,and_self]) (by simp only [he.1];abel)
  obtain ⟨z,hz,hz'⟩ := hq
  refine ⟨z,fun j => by simpa only [one_mul] using hz j,?_⟩
  simpa only [Function.comp_apply,sub_add_eq_sub_sub] using hz'

#print axioms abundant
#print axioms hereditary
end Cyclic.Orders.Joint.Total
end
