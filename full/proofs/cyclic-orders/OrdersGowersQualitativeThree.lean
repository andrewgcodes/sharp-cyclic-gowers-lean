import OrdersGowersQualitativeNet
import U3Theorem11

/-! In order three only the number of Heisenberg blocks varies. Take a
separate finite net for each possible number before fixing the period. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset U3
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

namespace Legacy

lemma heisenberg_step (d : ℕ) (i : Fin (3*d)) : (H.model d).w i ≤ 3-1 := by
  change H.weight i ≤ 3-1
  unfold H.weight
  split <;> decide

lemma heisenberg_decoder {d : ℕ} {F : H d → ℂ} {A L : ℝ}
    (h : H.Decoder A L F) : (H.model d).Decoder A L (fun x => F (H.read x)) := by
  refine ⟨fun x => h.1 _,fun x y => ?_⟩
  simpa only [H.dist,H.pack_read] using h.2 (H.read x) (H.read y)

theorem three_menu (D : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ S : Finset (Entry 3), ∀ (p : ℕ) [NeZero p] (f : ZMod p → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → Target D η f →
      ∃ A ∈ S, ∃ g : Cycle A.model p, η/2 ≤ ‖Regular.correlation f (A.term g)‖ := by
  choose S hS using fun d => net (s := 3) (H.model d) (heisenberg_step d) (half_pos he)
  refine ⟨(range (D+1)).biUnion S,?_⟩
  intro p _ f hf h
  obtain ⟨d,hd,a,ha,F,A,L,hA,hL,hs,hF,hcorr⟩ := h
  have hp : (H.model d).Linear p a.pack := by
    rw [Coord.Model.Linear,← H.pack_pow,H.integral_pack]
    exact ha
  obtain ⟨B,hB,g,hg⟩ := hS d p a.pack hp _ A L hA hL hs (heisenberg_decoder hF)
  refine ⟨B,mem_biUnion.mpr ⟨d,mem_range.mpr (Nat.lt_succ_of_le hd),hB⟩,g,
    net_bound hf hcorr B g (fun x => ?_)⟩
  simpa only [Coord.Model.orbit,← H.pack_pow,H.read_pack,H.orbit] using hg x

end Legacy

theorem weak_three : Weak 3 := by
  obtain ⟨C,_,H⟩ := U3.upper_of_prime U3.prime_case
  intro δ hd hu
  let D := ⌈(C:ℝ) * Real.logb 2 (2/δ)⌉₊
  have he : 0 < (δ/2)^C := by positivity
  obtain ⟨S,hS⟩ := Legacy.three_menu D he
  refine ⟨_,S,0,half_pos he,?_⟩
  intro p _ _ _ f hf h
  obtain ⟨t,ht,hw⟩ := H p δ hd hu f hf h
  have hle : t ≤ D := (Nat.cast_le (α := ℝ)).mp (ht.trans (Nat.le_ceil _))
  exact hS p f hf (hw.mono hle le_rfl)

theorem qualitative_three : Qualitative 3 := weak_three.qualitative

#print axioms Legacy.three_menu
#print axioms weak_three
#print axioms qualitative_three
end Cyclic.Orders.Nil.Balance
end
