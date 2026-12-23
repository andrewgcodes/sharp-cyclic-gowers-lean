import OrdersPilotAdapt

/-! After the additional ordinary cut, every recurrent word with
vanishing new coordinates has its global clock in the common set.
All constants for the cuts are independent of the recurrence
threshold. -/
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

set_option maxHeartbeats 1600000 in
theorem concentrate (b : ℕ) (hb : 1 ≤ b) (B : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ A : ℕ, ∃ C N : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {p d n m r : ℕ} [Fact (Nat.Prime p)] {U : Vec r} {W : Submodule ℝ (Vec r)}
      {R L : ℝ} {D E : Point (ZMod p) → Prop} {valid : Written p → Prop}
      {q : ZMod p → ZMod p → V} {F : ZMod p → V → ℝ},
      (2^(t^b))^2 < p → d ≤ A*t^b → m ≤ A*t^b →
      (∀ z, E z → D z) → eps (B*t^b) ≤ pr E →
      Separate (Response.sndDom D) q → Gap U W R →
      3*((2:ℝ)^(n+1)*(L+L)) ≤ R → 2^(n+1) ≤ p →
    ∀ X : Family U W L d m n D valid q F,
    ∃ (J : PoolData d (8*t^b) (C*t^(2*b+1)) (A*t^b) (fun a => (X a).basis))
      (P : Point (ZMod p) → Prop) (l : ℕ) (Z : ZMod p → Vec l),
      J.m ≤ C*t^(b+1) ∧ J.SmallSet ∧ eps (K*t^b) ≤ pr P ∧
      (∀ z, P z → E z) ∧ Lifts (K*t^b) Z ∧
      ∀ a j, valid j → (∑ i, j.2 i = 0) → eval (Z ∘ j.1) j.2 = 0 →
        eps n ≤ pr (Star P a j) → (X a).P j ∈ J.S := by
  let k := 1+8*b
  obtain ⟨K,hK,H'⟩ := Response.read_axis (V:=(Fin k → V) × (Fin k → V))
    (overhead k*(B+1)+(k+8)*k*2+2)
  refine ⟨K,hK,fun A => ?_⟩
  obtain ⟨C,N,hC,H⟩ := choose_pattern (V:=V) b hb A
  refine ⟨C,N,hC,?_⟩
  intro t ht hN p d n m r _ U W R L D E valid q F hp hd hm hsub he hq hg hr hp' X
  obtain ⟨u,J,Q,hJ,hS,hQ,hQE,hI,hc⟩ := H t ht hN hp hd hsub he X
  have hsize : 2 ≤ t^b := ht.trans (by simpa using Nat.pow_le_pow_right (show 0 < t by omega) hb)
  have hh := (eps_le (overhead_le B k _ (show 1 ≤ t^b by omega))).trans hQ
  obtain ⟨P,hP,hp₀,hZ⟩ := H' _ hsize (last p) Q (anchor u q) hh (section_freiman hq hI)
  obtain ⟨l,Z,hz,hzero⟩ := hZ.kill
  refine ⟨J,P,l,Z,hJ,hS,hp₀,fun z h => hQE z (hP z h),hz,?_⟩
  intro a j hj hs hv ha
  obtain ⟨c,hc'⟩ := Cube.pr_exists ((eps_pos _).trans_le ha)
  have h₀ := hzero j.1 j.2 (fun i _ => ⟨(a,c),hc' i⟩) hs hv
  apply hc (a,c,j.1 0) (hP _ (hc' 0))
  intro i
  rw [same_clock X hg hr hp' hq (fun z h => hI z (hP z h)) a j hj ha h₀ i]
  exact ((X _).bounded j).mono hm

#print axioms concentrate
end Pilot
end Cyclic.Orders.Joint
end
