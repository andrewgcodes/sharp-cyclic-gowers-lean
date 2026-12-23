import OrdersGowersNearFourLine
import OrdersFibreGraph
import Mathlib.Tactic.FinCases

/-! Refine every sufficiently dense section and discard only the thin
sections. A second pass keeps the first set of identities by restriction. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Spectrum
open Finset Sharp U3.Analytic Gowers Gowers.Glue
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n : ℕ} [NeZero p]

theorem sectionwise (hn : 1 ≤ n)
    (E : ZMod p × ZMod p → Prop) (ξ : ZMod p → ZMod p → ZMod p)
    (f : ZMod p → ZMod p → ℝ) (hf : ∀ x, unit (f x)) (he : eps n ≤ pr E)
    (hm : ∀ x y, E (x,y) → eps n ≤ mass (f x) y (ξ x y)) :
    ∃ S : ZMod p × ZMod p → Prop, (∀ z, S z → E z) ∧ eps (1202*n) ≤ pr S ∧
      ∀ x, Freiman (fun y => S (x,y)) (fun y => ((ξ x y).val:ℝ)/p) := by
  let U := fun x => eps (2*n) ≤ pr (fun y => E (x,y))
  have hsec (x) : ∃ D : ZMod p → Prop, (∀ y, D y → E (x,y)) ∧
      (U x → eps (600*(2*n)) ≤ pr D) ∧ Freiman D (fun y => ((ξ x y).val:ℝ)/p) := by
    by_cases hx : U x
    · obtain ⟨D,hd,hp,hF⟩ := line (n := 2*n) (by omega) (hf x)
        (fun y => E (x,y)) (ξ x) hx
        (fun y hy => (eps_le (by omega : n ≤ 2*n)).trans (hm x y hy))
      exact ⟨D,hd,fun _ => hp,hF⟩
    exact ⟨fun _ => False,fun _ h => h.elim,fun h => (hx h).elim,
      fun _ _ _ _ h => h.elim⟩
  choose D hd hp hF using hsec
  refine ⟨fun z => D z.1 z.2,fun z => hd z.1 z.2,?_,hF⟩
  rw [show 1202*n = 2*n + 600*(2*n) by omega,Ordered.eps_add']
  exact (mul_le_mul_of_nonneg_right (Ordered.prune_both hn he) (eps_pos _).le).trans
    (Cube.pr_partial U D hp)

theorem both (hn : 1 ≤ n) {f : ZMod p → ℝ} (hf : unit f)
    (E : ZMod p × ZMod p → Prop) (ξ : ZMod p → ZMod p → ZMod p)
    (he : eps n ≤ pr E)
    (h₁ : ∀ x y, E (x,y) → eps n ≤ mass (row f x) y (ξ x y))
    (h₂ : ∀ x y, E (x,y) → eps n ≤ mass (row f y) x (ξ x y)) :
    ∃ S : ZMod p × ZMod p → Prop, (∀ z, S z → E z) ∧ eps (1202*(1202*n)) ≤ pr S ∧
      Separate S (fun x y => ((ξ x y).val:ℝ)/p) := by
  obtain ⟨D,hd,hp,hF⟩ := sectionwise hn E ξ (row f) (row_unit hf) he h₁
  have hswap (S : ZMod p × ZMod p → Prop) :
      pr (fun z : ZMod p × ZMod p => S (z.2,z.1)) = pr S :=
    Ordered.pr_bij (Equiv.prodComm _ _) S
  obtain ⟨T,ht,hq,hG⟩ := sectionwise (n := 1202*n) (by omega)
    (fun z => D (z.2,z.1)) (fun y x => ξ x y) (row f) (row_unit hf)
    (hp.trans_eq (hswap _).symm)
    (fun y x h => (eps_le (by omega : n ≤ 1202*n)).trans (h₂ x y (hd _ h)))
  have hs (x y) : T (y,x) → D (x,y) := ht (y,x)
  refine ⟨fun z => T (z.2,z.1),fun z hz => hd _ (hs _ _ hz),hq.trans_eq (hswap _).symm,
    ?_,hG⟩
  intro x a b c d ha hb hc hd he
  exact hF x a b c d (hs x a ha) (hs x b hb) (hs x c hc) (hs x d hd) he

#print axioms both
end Cyclic.Orders.NearFour.Spectrum
end
