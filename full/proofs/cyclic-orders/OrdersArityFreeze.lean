import OrdersArityRemove

/-! First freeze the endpoint by full overlap.
The same endpoint is then used at every value of the
clock and at every corner of the rectangle. -/
noncomputable section
namespace Cyclic.Orders.Joint.Arity
open Gowers Finset
open Cyclic.Orders.Flag (X avg der corner Word)
open Cyclic.Orders.Flag.Removal (phaseDiff)
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r : ℕ} [Fact (Nat.Prime p)] {f : ZMod p → ℂ}
variable {d : ℕ} {η : ℝ}


lemma freeze_clock (V : X p (d+1) → ZMod p → ℂ) (h : η ≤ directMass f V) :
    ∃ b, η ≤ ‖𝔼 u, localScore f V b u‖ := by
  obtain ⟨b,hb⟩ := Pin.freeze (K:=fun v => paired (V v)) (f:=f) (η:=η) (by
    simp only [paired_overlap]
    exact h)
  rw [expect_cons] at hb
  simp only [Pin.test,Fin.tail_cons,Fin.cons_zero] at hb
  exact ⟨b,hb⟩

lemma freeze_rectangle (hr : 1 ≤ r) (hf : Bdd f) (V : X p r → ZMod p → ℂ)
    {B : Fin r → X p r → ZMod p → ℂ} (hb : omitFactors B) (b : ZMod p)
    (hη : 0 ≤ η) (h : η ≤ ‖𝔼 u, localScore f (withFactors V B) b u‖) :
    ∃ c, η^(2^r) ≤ 𝔼 u, cleanScore f V b u c := by
  have hn := h.trans (RCLike.norm_expect_le (K:=ℂ))
  have he := (pow_le_pow_left₀ hη hn (2^r)).trans
    (expect_power (fun u => ‖localScore f (withFactors V B) b u‖)
      (fun _ => norm_nonneg _) (by positivity))
  have hc := he.trans (expect_le_expect (fun u _ => clean_step hr hf V hb b u))
  rw [expect_comm] at hc
  obtain ⟨c,_,h'⟩ := exists_le_of_le_expect univ_nonempty hc
  exact ⟨c,h'⟩

theorem remove_factors (hf : Bdd f) (V : X p (d+1) → ZMod p → ℂ)
    {B : Fin (d+1) → X p (d+1) → ZMod p → ℂ} (hb : omitFactors B)
    (hη : 0 ≤ η) (h : η ≤ directMass f (withFactors V B)) :
    ∃ b c, η^(2^(d+1)) ≤ 𝔼 u, cleanScore f V b u c := by
  obtain ⟨b,hb'⟩ := freeze_clock _ h
  exact ⟨b,freeze_rectangle (by omega) hf V hb b hη hb'⟩

#print axioms freeze_clock
#print axioms freeze_rectangle
#print axioms remove_factors

end Cyclic.Orders.Joint.Arity
end
