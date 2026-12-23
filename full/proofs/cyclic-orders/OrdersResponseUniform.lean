import OrdersResponseSelect

noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
open NearFour (Vec Lifts)
variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem choose_chart (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ M : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ (D : ZMod p × ZMod p → Prop) (q : ZMod p → ZMod p → V),
      eps (A*t^b) ≤ pr D → Separate D q →
      ∃ S, (∀ z, S z → D z) ∧ eps (C*t^b) ≤ pr S ∧
        Chart (C*t^b) (C*t^(b+1)) S q := by
  obtain ⟨C,hC,h⟩ := pair_chart b hb A ha
  refine ⟨5*C+8,by omega,fun t ht => ?_⟩
  obtain ⟨M,hM⟩ := h t ht
  refine ⟨M,?_⟩
  intro p _ hp D q hD hq
  obtain ⟨S,hSD,hS,r,s,d,Z,Y,U,P,Q,hZ,hY,hd,hrep⟩ := hM hp D q hD hq
  have hs : Separate S q :=
    ⟨fun a x y z w hx hy hz hw => hq.1 a _ _ _ _ (hSD _ hx) (hSD _ hy) (hSD _ hz) (hSD _ hw),
     fun a x y z w hx hy hz hw => hq.2 a _ _ _ _ (hSD _ hx) (hSD _ hy) (hSD _ hz) (hSD _ hw)⟩
  obtain ⟨E,hE,he,hc⟩ := chart hZ hY hd hs hS hrep
  have hl : 5*(C*t^b)+8 ≤ (5*C+8)*t^b := by
    rw [add_mul,mul_assoc 5]
    have := Nat.le_mul_of_pos_right 8 (by positivity : 0 < t^b)
    omega
  have hi := Nat.mul_le_mul_right (t^b) (by omega : C ≤ 5*C+8)
  refine ⟨E,fun z hz => hSD z (hE z hz),(eps_le hl).trans he,?_⟩
  obtain ⟨r,s,d,Z,Y,U,P,Q,I,hZ,hY,hsize,hI,hq',hh⟩ := hc
  refine ⟨r,s,d,Z,Y,U,P,Q,I,hZ.mono hi,hY.mono hi,
    hsize.trans (Nat.mul_le_mul_right _ (by omega)),hI,hq',?_⟩
  intro a x hx
  obtain ⟨e,hb',hg,hv⟩ := hh a x hx
  exact ⟨e,fun j => (hb' j).trans (pow_le_pow_right₀ (by norm_num) hi),hg,hv⟩

#print axioms choose_chart
end Cyclic.Orders.Joint.Response
end
