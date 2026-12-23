import OrdersPilotClock

/-! Apply the pilot argument inside an arbitrary current subset.
The incidence equations for comparison may still be read on the
unchanged historical domain. -/
noncomputable section
namespace Cyclic.Orders.Joint
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Response (Point Written Ends Ten Slots Letter Readable)
namespace Pilot
variable {p n k b : ℕ} [Fact (Nat.Prime p)] {V : Type} [AddCommGroup V] [Module ℝ V]
open Cyclic.Orders.Joint.Drift (Space)
variable {d m r : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {L : ℝ}

def overhead (k : ℕ) := (1+(k+1)+2*k)*2

lemma cost_le (n k : ℕ) : cost n k ≤ overhead k*(n+1)+(k+8)*k*2+2 := by
  unfold cost overhead price limit
  nlinarith

lemma overhead_le (A k t : ℕ) (ht : 1 ≤ t) :
    cost (A*t) k ≤ (overhead k*(A+1)+(k+8)*k*2+2)*t := by
  apply (cost_le _ _).trans
  have h := Nat.mul_le_mul_left (overhead k)
    (show A*t+1 ≤ (A+1)*t by rw [add_mul,one_mul];omega)
  have hh := Nat.le_mul_of_pos_right ((k+8)*k*2) ht
  rw [add_mul _ 2 t,add_mul (overhead k*(A+1)) _ t,mul_assoc (overhead k)]
  omega

omit [Module ℝ V] in
theorem choose_pattern (b : ℕ) (hb : 1 ≤ b) (A : ℕ) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {p d n m r l : ℕ} [Fact (Nat.Prime p)] {U : Vec r} {W : Submodule ℝ (Vec r)}
      {L : ℝ} {D E : Point (ZMod p) → Prop} {valid : Written p → Prop}
      {q : ZMod p → ZMod p → V} {F : ZMod p → V → ℝ},
      (2^(t^b))^2 < p → d ≤ A*t^b → (∀ z, E z → D z) → eps l ≤ pr E →
    ∀ X : Family U W L d m n D valid q F,
    ∃ (u : Pattern (ZMod p) (1+8*b)) (B : PoolData d (8*t^b) (C*t^(2*b+1))
      (A*t^b) (fun a => (X a).basis)) (P : Point (ZMod p) → Prop),
      B.m ≤ C*t^(b+1) ∧ B.SmallSet ∧ eps (cost l (1+8*b)) ≤ pr P ∧
      (∀ z, P z → E z) ∧ (∀ z, P z → Incidence D u z) ∧
      ∀ z, P z → B.captures (partner z.1 u) := by
  obtain ⟨C,N,hC,H⟩ := select b hb A
  refine ⟨C,N,hC,?_⟩
  intro t ht hN p d n m r l _ U W L D E valid q F hp hd hsub he X
  let E' := fun (x : ZMod p × ZMod p) (a : ZMod p) => E (a,x)
  have he' : eps l ≤ pr (Function.uncurry E') :=
    he.trans_eq (Ordered.pr_bij (Equiv.prodComm ..) E).symm
  obtain ⟨u,B,hB,hS,h⟩ := H t ht hN hp (Drift.annihilated (p:=p)) hd
    (fun a => (X a).basis) E' he'
  refine ⟨u,B,_,hB,hS,h,fun z hz => hz.1.1,?_,fun _ hz => hz.2⟩
  intro z hz
  refine ⟨hsub _ hz.1.1,fun i => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hz.1.2 i
  exact ⟨hsub _ h₁,hsub _ h₂,hsub _ h₃⟩

#print axioms choose_pattern
end Pilot
end Cyclic.Orders.Joint
end
