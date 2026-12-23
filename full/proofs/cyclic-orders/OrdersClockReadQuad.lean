import OrdersClockReadCarry

/-! One bit for wraparound and one defect index
suffice for a popular collection of exact short-word tests on
the prime cycle. -/
noncomputable section
namespace Cyclic.Orders.Joint.Digits
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open NearFour (Vec Lifts Regular defect)
open NearFour.Slope (Y read alt4)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open NearFour.Metric (Close)
open Drift (step real project Space)
open scoped Classical BigOperators
set_option autoImplicit false
variable {n k b m l d p r s e : ℕ} [NeZero m] [NeZero p]
   {W : Fin d → ℝ} {f : ZMod m → ℝ}



omit [NeZero m] in
theorem quadruples (n : ℕ) (h : Walks.Palette n (boxBalls e W) f) (p : ℕ) [NeZero p] :
    eps (12*(n+1)) ≤ pr (fun q : ZMod p × ZMod p × ZMod p =>
      IBox (n+1+e) W (alt4 (f ∘ restrict m) q)) := by
  obtain ⟨P,hP⟩ := h
  choose j hj using hP
  let c := fun a b : ZMod p => (j (restrict m a) (restrict m b),carry a b)
  have hc : Fintype.card (Idx n × Bool) = 2^(n+1) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
  let σ := Fintype.equivFinOfCardEq hc
  have ht : eps (n+1) ≤ pr (fun _ : ZMod p × Unit => True) := by
    rw [Cube.pr_true]
    simpa [eps] using (eps_le (show 0 ≤ n+1 by omega))
  have hq := Ordered.many_quads (l:=n+1) (fun a b => σ (c a b))
    (fun (_ : ZMod p) (_ : Unit) => True) (by omega) ht
  apply hq.trans
  apply Cube.pr_mono
  rintro ⟨a,b,u⟩ ⟨hh,_⟩
  let v := a+b-u
  have he : a+b=u+v := by unfold v;abel
  obtain ⟨hk,hc'⟩ := Prod.mk.inj (show c a b = c u v from σ.injective hh)
  have h₁ := hj (restrict m a) (restrict m b)
  have h₂ := hj (restrict m u) (restrict m v)
  have hs : restrict m a + restrict m b = restrict m u + restrict m v :=
    restrict_sum he hc'
  rw [hs,hk] at h₁
  have hh := (boxBalls e W).minus h₁ h₂
  have hb : n+n ≤ 2^(n+1) := by
    rw [pow_succ,mul_two]
    exact Nat.add_le_add Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  have hu := Walks.from_radius hh hb
  simp only [alt4,Function.comp_apply]
  unfold v at hu
  convert hu using 1
  abel

#print axioms quadruples
end Cyclic.Orders.Joint.Digits
end
