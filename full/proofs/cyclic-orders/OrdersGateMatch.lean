import OrdersGateShort

/-! A single additive readout corrects all residues. The
error is small on points and exact on the shorter tested relations. -/
noncomputable section
namespace Cyclic.Orders.Joint.Test
open Finset
open Sharp (Z eps)
open Menu (eval cost)
open NearFour.Metric (quotient quot_int residue_unique)
open scoped Classical BigOperators
set_option autoImplicit false
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J k s n : ℕ} {A : I → Z m} {z : W → I} {o : I}

omit [Nonempty W] in
lemma Sparse.restrict (h : Sparse A z q J) (hn : n ≤ q) : Sparse A z n J :=
  ⟨h.1,fun U hU => h.2 U fun w hw => (hU w hw).trans (Nat.pow_le_pow_right (by decide) hn)⟩

def Tests (A : I → Z m) (n : ℕ) (w : I → ℤ) : Prop :=
  cost w ≤ 2^n ∧ eval A w = 0

theorem match_errors (h : Sparse A z q J) (ho : A o = 0)
    (hk : J+2 ≤ 2^k) (hq : horizon k s ≤ q) (hs : n+2 ≤ s)
    {f : I → ℝ} (hf : f o = 0) (ht : Flat (2^q) A f) :
    ∃ (L : Z m →+ ℝ) (e : I → ℝ), e o = 0 ∧
      (∀ i, |e i| ≤ eps s) ∧ (∀ i, quotient (f i - e i) = quotient (L (A i))) ∧
      ∀ w, Tests A n w → ∀ b, quotient (eval f w) = quotient b → |b| ≤ 1/16 → eval e w = b := by
  obtain ⟨L,hL⟩ := approximate o ho (h.restrict hq) hk f hf
    (fun w hw => ht w (hw.trans (Nat.pow_le_pow_right (by decide) hq)))
  let e := fun i => f i - L (A i) - round (f i - L (A i))
  have he (i : I) : quotient (f i-e i) = quotient (L (A i)) := by
    rw [show f i-e i = L (A i) + round (f i-L (A i)) by unfold e;ring,map_add,quot_int,add_zero]
  refine ⟨L,e,by simp [e,hf,ho],hL,he,?_⟩
  intro w hw b hB hb
  have hu := congrArg (fun u : I → UnitAddCircle => eval u w) (funext he)
  rw [Menu.eval_map,Menu.eval_sub,Menu.eval_map,Menu.eval_map,hw.2,map_zero,map_zero,
    map_sub,sub_eq_zero] at hu
  exact unique_short (eval_small (f:=e) hL hs hw.1) hb (hu.symm.trans hB)

#print axioms match_errors
end Cyclic.Orders.Joint.Test
end
