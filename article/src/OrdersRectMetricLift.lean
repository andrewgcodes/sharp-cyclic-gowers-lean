import OrdersRectMetricLiftInput

/-! The short-coordinate lift of a whole split table. Only the short
rational coordinate space is projected. The output readout and all its
source columns remain unchanged. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Coefficients Denom.Exact Short
set_option autoImplicit false

namespace Lifting

def finalSize (b L : ℕ) := L + (L^b)^100 + 1 + (L + (L^b)^100 * (L^b * L))

lemma growth (m r a b : ℕ) : Growth (fun L => finalSize b (size m r a L)) := by
  have hc : Growth (count m r a) :=
    (Growth.const (diffCost m r)).mul ((Growth.const a).mul Growth.base)
  have hs : Growth (size m r a) := ((Growth.base.pow a).add (Growth.const 1)).mul hc
  have hv := hs.pow b
  have ht := hv.pow 100
  exact ((hs.add ht).add (Growth.const 1)).add (hs.add (ht.mul (hv.mul hs)))

variable {m r n L t d e b n' W : ℕ} {H V : Type} [AddCommGroup H] [Fintype H]
  [AddCommGroup V] [Module ℚ V] {P : Fin e → V} {B : Balls V}
  {A : Finset V} {F G : Tab m r H V} {U : (Fin d → ℚ) →ₗ[ℚ] V}
  {X : Tab m r H (Fin d → ℚ)}

lemma finish (hb : 1 ≤ b) (hr : ResolveAt m r b) (hB : Lift.Stable B)
    (hn : 2 ≤ n) (hL : n ≤ L) (hd : d ≤ L) (hU : Columns L A U)
    (hG : Table m r n L (Thick B (L*t) (RBox L P)) G) (he : E m r n (F-G))
    (hX : ∀ p x z, SmallVec (2^L) (X p x z))
    (hx : ∀ p x z, Thick B (L*t) (RBox L P) (G p x z - U (X p x z)))
    (hn' : b*n ≤ n') (hw : finalSize b L ≤ W) :
    Model m r n' W B (W*t) A P F := by
  have hp := hn.trans hL
  have hk : L ≤ L^b := Nat.le_self_pow (by omega) _
  have hl : L^b ≤ (L^b)^100 := Nat.le_self_pow (by decide) _
  have hm : (L^b)^100 ≤ W := by unfold finalSize at hw; omega
  have hL' := hk.trans (hl.trans hm)
  obtain ⟨π,hπ⟩ := Coefficients.project (t := L^b*(L*t)) hB (hp.trans hk) (hd.trans hk) P U
  obtain ⟨hreg,hshort⟩ := hr hn hL hd B hB P G U X hG hX hx π
    (fun v hv => (hπ v hv).2.2)
  have hπ' (p x z) := hπ _ ((hX p x z).bits_mono hk)
  refine ⟨d,fun p x z => π (X p x z),U,hd.trans hL',
    ⟨hreg.mono hn',fun p => (hshort p).mono hn' (hl.trans hm),
      fun p x z => (hπ' p x z).1.bits_mono hm⟩,hU.mono hL',
    F-G,he.mono ((Nat.le_mul_of_pos_left _ hb).trans hn'),fun p x z => ?_⟩
  simp only [Pi.sub_apply,sub_sub_sub_cancel_left]
  have hh := thick_add (hx p x z) (hπ' p x z).2.1
  rw [sub_add_sub_cancel,← mul_assoc (L^b),← mul_assoc ((L^b)^100),← add_mul] at hh
  unfold finalSize at hw
  exact hh.mono (Nat.mul_le_mul_right _ (by omega)) (fun _ hy => hy.mono (by omega))

#print axioms finish
end Lifting

theorem lift (m r : ℕ) (h : Coefficients.TableReturn m r)
    (hr : ∃ c : ℕ, 1 ≤ c ∧ Coefficients.ResolveAt m r c) :
    ∃ c : ℕ, 1 ≤ c ∧ Coefficients.LiftAt m r c := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,hr⟩ := hr
  obtain ⟨e,he⟩ := Lifting.growth m r a b
  let c := b*(diffCost m r*a)+e+1
  refine ⟨c,by unfold c; omega,?_⟩
  intro n L t d hn hl hd H V _ _ _ _ B hB A F P hA hf hp hF
  obtain ⟨k,U,G,X,hk,hU,hG,hE,hX,hx⟩ := Lifting.input ha h hB hn hl hd hA hf hp hF
  have hn' := hn.trans (Lifting.count_pos m r ha)
  refine Lifting.finish hb hr hB hn' (Lifting.count_le m r a hl) hk hU hG hE hX hx ?_ ?_
  · unfold Lifting.count
    rw [← mul_assoc,← mul_assoc,mul_assoc b]
    exact Nat.mul_le_mul_right _ (by unfold c; omega)
  · exact (he L (hn.trans hl)).trans (Nat.pow_le_pow_right (by omega) (by unfold c; omega))

#print axioms lift
end Cyclic.Orders.Rect.Metric
end
