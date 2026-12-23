import OrdersGowersExactFourCarry
import OrdersReturnExactFourDouble
import OrdersFibreExactFour

/-! Convert an arbitrary separately affine comparison into one common
symmetric trilinear packet. Both the underlying signal and its character
lists remain fixed. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Sharp Gowers
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r i j : ℕ}

namespace Test
section
variable [NeZero p] {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {f : ZMod p → ℝ} {V W : Index p → Form m}

lemma change_test (hi : i ≤ j) {E : Index p → Prop} (he : eps j ≤ Cube.pr E)
    (hc : ∀ h, E h → good i f γ χ V h ∧ V h = W h) :
    Strong j f γ χ W := by
  refine he.trans (Cube.pr_mono fun h hh => ?_)
  obtain ⟨hv,hw⟩ := hc h hh
  apply good.mono _ hi
  unfold good
  rw [← hw]
  exact hv

end

theorem polish :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p m r n : ℕ} [Fact (Nat.Prime p)], 2 < p → 2 ≤ n → m+r ≤ 2^n →
    ∀ (f : ZMod p → ℝ) (γ : Fin m → ZMod p) (χ : Fin r → ZMod p)
      (Z : ZMod p → Vec m) (T : Tri m) (V : Index p → Form m),
      Glue.unit f → Lifts n Z → StableGrid n Z → (∀ x, Congruent γ x (Z x)) →
      (∃ i, γ i = 1) → Leading Z T V → Strong n f γ χ V →
      ∃ s₁ s₂ E, Packet (C*n) f γ χ Z (averaged T) s₁ s₂ E := by
  obtain ⟨a,ha,amp⟩ := amplify doubling kernels
  let C := a*(a+4)
  have hc : 1 ≤ C := Nat.mul_pos ha (by omega)
  refine ⟨C,hc,?_⟩
  intro p m r n _ hp hn hd f γ χ Z T V hf hz hstab hchar hclock hl hs
  obtain ⟨s,t,hst⟩ := (amp hp hn hd hf hs).2
  obtain ⟨b,c,D,hD,hv⟩ := freeze hz.regular s t hst
  let W := fun h => replace Z T (proper V s) t h b c
  have hW : Strong (a*n+n*4) f γ χ W := by
    refine change_test (V := diag (proper V s) t) (i := a*n) (by omega) hD ?_
    intro h hh
    obtain ⟨hx,hb,hc⟩ := hv _ hh
    exact ⟨hx,frozen hp hl s t h hb hc⟩
  have hle : n ≤ a*n+n*4 := by omega
  obtain ⟨u,hu⟩ := (amp hp (hn.trans hle)
    (hd.trans (Nat.pow_le_pow_right (by decide) hle)) hf hW).1
  rw [show a*(a*n+n*4) = C*n by unfold C; ring] at hu
  have hg := replaced Z T (proper V s) t b c
  have hn' : n ≤ C*n := Nat.le_mul_of_pos_left _ hc
  refine ⟨u.1,u.2,good (C*n) f γ χ (proper W u),PairProof.lift_up hz hn',
    PairProof.stable_up hstab hn',hchar,hclock,averaged_symm T,hu,?_⟩
  intro h hh
  change eps (C*n) ≤ mass f h (Tracks γ χ _ (proper W u h)) at hh
  have he : ⇑(proper W u h) =
      fun l => averaged T l (edge Z u.1 h.1) (edge Z u.2 h.2) := funext (hg.proper_eq u h)
  rw [he] at hh
  exact hh

end Test
open Test

theorem Packet.increase [NeZero p] {f : ZMod p → ℝ} {γ : Fin m → ZMod p}
    {χ : Fin r → ZMod p} {Z : ZMod p → Vec m} {T : Tri m}
    {s₁ s₂ : ZMod p} {E : Index p → Prop}
    (h : Packet i f γ χ Z T s₁ s₂ E) (hi : i ≤ j) : Packet j f γ χ Z T s₁ s₂ E := by
  refine ⟨PairProof.lift_up h.lifts hi,PairProof.stable_up h.stable hi,
    h.char,h.clock,h.symm,(eps_le hi).trans h.popular,?_⟩
  let V : Index p → Test.Form m :=
    fun z => atPair T (edge Z s₁ z.1) (edge Z s₂ z.2)
  exact fun z hz => good.mono (f := f) (γ := γ) (χ := χ) (V := V) (h := z) (h.measured z hz) hi

#print axioms Test.polish
#print axioms Packet.increase
end Cyclic.Orders.NearFour.Exact
end
