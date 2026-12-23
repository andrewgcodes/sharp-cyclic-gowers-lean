import OrdersGroupsModel

/-! Make the shared multiplier disappear after freezing
one label. In all coordinates the private and inherited lists
are concatenated before division. -/
noncomputable section
namespace Cyclic.Orders.Joint.Groups
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open CommonTest (Laws)
open Batch (project)
open Cyclic.Orders.NearFour.PairProof
open Rect (fixBox Samples)
open Cube (pr_mono)
variable {v h : ℕ} {F : ZMod p → ZMod p → Vec v} {Y : ZMod p → Vec r}
  {B : AxisFamily n Y} {U : Vec d}
open Stencil (height bits)
variable (G : Series j e B F U)


def fee (n c : ℕ) := 6*(4*n)+c

lemma signed {P : Vec m} {x : ℝ} (h : Wide.Pair P U k k x) :
    IBox k (Fin.append P U) x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ha.append hb

theorem bind {q c : ℕ} (hq : 1 ≤ q)
    {g : ZMod p → Vec (Count v B.m)} {T : Idx c → Vec (Count v B.m)}
    {u : ZMod p → Idx c} {P : Vec (c*Count v B.m)}
    (hg : eps (6*(4*n)) ≤ pr (fun a => G.domain a ∧ g a = view G a))
    (hP : ∀ x i, Wide.Pair P U c c ((q • g x - T (u x)) i)) :
    ∃ (S : ZMod p → Prop) (o : ZMod p), G.domain o ∧
      eps (fee n c) ≤ pr S ∧ (∀ a, S a → G.domain a) ∧
      ∃ V : Vec (c*Count v B.m+d),
        ∀ a, S a → ∀ i, IBox (c+1) V (view G a i - view G o i) := by
  obtain ⟨w,hw⟩ := Return.pigeon _ u hg
  obtain ⟨o,⟨ho,hg₀⟩,hu⟩ := Cube.pr_exists ((eps_pos _).trans_le hw)
  refine ⟨_,o,ho,hw,fun _ h => h.1.1,Batch.divide q (Fin.append P U),?_⟩
  intro a ha i
  have h := (signed (hP a i)).sub (signed (hP o i))
  simp only [Pi.sub_apply,Pi.smul_apply,ha.2,hu,hg₀,ha.1.2,sub_sub_sub_cancel_right] at h
  apply Batch.quotient hq
  rwa [smul_sub]

#print axioms bind
end Cyclic.Orders.Joint.Groups
end
