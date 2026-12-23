import OrdersControlExactFourEstimate
import OrdersControlNearFourParallel
import OrdersControlNearFour

/-! Apply the uniform suspension to the sparse integral action.
Its input scale bounds both the matrix size and the chart data. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

namespace Primitive
open Gate.Compiler (Z)
open Row
open scoped Matrix
variable {r : ℕ} {Y : Type}

theorem block :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {p r n D : ℕ} [NeZero p] {Y : Type} [Fintype Y] [DecidableEq Y]
      {S : Shape r Y} {f : Op r Y} (h : Action S f)
      {u : ZMod p → Vec r} {w : ZMod p → ℂ} {R : ℝ}, 16 ≤ R →
      (Fintype.card (Row r Y) : ℝ) ≤ R → (S.pat.dim 1 : ℝ) ≤ R →
      16*(Fintype.card (Row r Y)+S.pat.dim 1) ≤ D → 2 * R^c ≤ (2:ℝ)^n →
      Stable R u w → ∀ F, h.Error R F → ∀ (a : ZMod p) (φ : ZMod p →+ ZMod p),
        Block D n (fun x => signal u w F (a+φ x)) := by
  obtain ⟨c,hc,estimate⟩ := quotient_estimate
  obtain ⟨e,he,clock⟩ := pattern_pull_uniform
  refine ⟨c*e,Nat.mul_pos hc he,?_⟩
  intro p r n D _ Y _ _ S f h u w R hR hcard hdim hD hn hs F hF a φ
  have h₁ : 1 ≤ R := by linarith
  have hm := le_self_pow₀ h₁ (show c ≠ 0 by omega)
  have hw : ∃ i, S.pat.wt i < 3 := ⟨base,by change 0 < 3;decide⟩
  obtain ⟨d,hd,J,hJ,h₁',h₂',hc'⟩ :=
    clock S.pat 1 hw ((by linarith : 2 ≤ R).trans hm) (hcard.trans hm) (hdim.trans hm)
  have horb := (h.poly hs.1).comp_add φ a
  have ht := estimate h hR hcard hdim hs F hF
  rw [pow_mul] at hn
  intro N _ t q
  let G := S.pat.model 1
  refine Clock.assemble (ι := Unit) (d := fun _ => S.pat.dim 1) (e := fun _ => d)
    (p := p) (N := N) (D := D) (fun _ => G) (fun _ => J)
    (fun _ x => h.point (u (a+φ x))) (fun _ => horb)
    (show 0 ≤ R^c by positivity) (by positivity) hn ?_
    (fun _ => hJ) (fun _ => h₁') (fun _ => h₂') (fun _ => hc')
    (fun x => signal u w F (a+φ x)) (fun _ => signal_unit hs F _) ?_ t q
  · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_smul]
      using hd.trans hD
  intro x y δ _ hh
  exact (ht _ _).trans (mul_le_mul_of_nonneg_left (hh ()) (by positivity))

#print axioms block
end Primitive
end Cyclic.Orders.NearFour.Exact
end
