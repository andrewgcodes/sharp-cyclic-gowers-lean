import OrdersPilotTask

/-! Freeze a finite list of ordered comparisons, each time
keeping the original historical data. -/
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
open NearFour.Slope (Gap)
open Cyclic.Orders.Joint.Drift (Space)
open Cyclic.Orders.Joint.Probe (Controlled)
variable {r d m t : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {L R : ℝ}
  {D : Point (ZMod p) → Prop}

def Take (V : Type) [AddCommGroup V] (j b B : ℕ) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ A : ℕ, ∃ J N : ℕ, 1 ≤ J ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {p d n m r : ℕ} [Fact (Nat.Prime p)] {U : Vec r} {W : Submodule ℝ (Vec r)}
      {R L : ℝ} {D E : Point (ZMod p) → Prop},
      (2^(t^b))^2 < p → d ≤ A*t^b → m ≤ A*t^b →
      (∀ z, E z → D z) → eps (B*t^b) ≤ pr E →
      Gap U W R → 3*((2:ℝ)^(n+1)*(L+L)) ≤ R → 2^(n+1) ≤ p →
    ∀ Y : Fin j → Task V U W L d m n D,
      ∃ P, (∀ z, P z → E z) ∧ eps (C*t^b) ≤ pr P ∧ ∀ i, Fits (Y i) A J C t b P

set_option maxHeartbeats 1200000 in
theorem single (b : ℕ) (hb : 1 ≤ b) (B : ℕ) : Take V 1 b B := by
  obtain ⟨K,hK,H₀⟩ := concentrate (V:=V) b hb B
  refine ⟨K,hK,fun A => ?_⟩
  obtain ⟨C,N,hC,H⟩ := H₀ A
  let J := 2*C+K
  have h₁ : 2*C ≤ J := by unfold J; omega
  have h₂ : K ≤ J := by unfold J; omega
  refine ⟨J,N,hK.trans h₂,?_⟩
  intro t ht hN p d n m r _ U W R L D E hp hd hm hsub he hg hr hp' Y
  let X := Y 0
  obtain ⟨B₀,P,l,Z,hw,hS,hP,hE,hZ,h⟩ := H t ht hN hp hd hm
    (D:=D ∘ X.order) (E:=E ∘ X.order) (fun z h => hsub _ h)
    (he.trans_eq (Cube.pr_equiv X.order E).symm) X.separate hg hr hp' X.clocks
  let Q := P ∘ X.order.symm
  refine ⟨Q,fun z hz => by simpa using hE (X.order.symm z) hz,
    hP.trans_eq (Cube.pr_equiv X.order.symm P).symm,?_⟩
  intro i
  rw [Subsingleton.elim i 0]
  change Fits X A J K t b Q
  have hsmall := Probe.control hS hw
  have hj : 2*(C*t^(2*b+1)) ≤ J*t^(2*b+1) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h₁
  have H₀ : Result X (A*t^b) (2*(C*t^(2*b+1))) (8*t^b) (K*t^b) (C*t^(b+1)) Q := by
    refine ⟨B₀.S,l,Z,hsmall,hZ,?_⟩
    intro a j hj' h0 h' he'
    exact h a j hj' h0 h' (by simpa only [Q,Function.comp_assoc,Equiv.symm_comp_self,
      Function.comp_id] using he')
  exact Result.mono H₀ (fun _ hx => hx) hj le_rfl
    (Nat.mul_le_mul_right _ (show C ≤ J by omega))

set_option maxHeartbeats 1200000 in
theorem many (j b : ℕ) (hb : 1 ≤ b) (B : ℕ) :
    Take V j b B := by
  induction j generalizing B with
  | zero =>
    refine ⟨B+1,Nat.succ_pos _,fun A => ⟨1,0,le_rfl,?_⟩⟩
    intro t _ _ p d n m r _ U W R L D E _ _ _ _ he _ _ _ Y
    exact ⟨E,fun _ h => h,(eps_le (Nat.mul_le_mul_right _ (Nat.le_succ B))).trans he,
      fun i => Fin.elim0 i⟩
  | succ j ih =>
    obtain ⟨C,hC,G⟩ := single (V:=V) b hb B
    obtain ⟨K,hK,G'⟩ := ih C
    refine ⟨max C K,hK.trans (le_max_right ..),fun A => ?_⟩
    obtain ⟨J,N,hJ,H⟩ := G A
    obtain ⟨J',M,_,H'⟩ := G' A
    refine ⟨max J J',max N M,hJ.trans (le_max_left ..),?_⟩
    intro t ht hN p d n m r _ U W R L D E hp hd hm hsub he hg hr hp' Y
    obtain ⟨P,h₀,h₁,h₂⟩ := H t ht (le_of_max_le_left hN) hp hd hm hsub he hg hr hp'
      (fun _ => Y 0)
    obtain ⟨Q,h₃,h₄,h₅⟩ := H' t ht (le_of_max_le_right hN) hp hd hm
      (fun z hz => hsub z (h₀ z hz)) h₁ hg hr hp' (fun i => Y i.succ)
    refine ⟨Q,fun z hz => h₀ z (h₃ z hz),
      (eps_le (Nat.mul_le_mul_right _ (le_max_right ..))).trans h₄,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Fits.mono (h₂ 0) h₃ (le_max_left ..) (le_max_left ..)
    | succ i => exact Fits.mono (h₅ i) (fun _ h => h) (le_max_right ..) (le_max_right ..)

#print axioms many
end Pilot
end Cyclic.Orders.Joint
end
