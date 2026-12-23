import OrdersClockLinear201
import OrdersClockBox

/-! A single box for an arbitrary collection of recurrent
letters at one occupied label. Its generator budget depends on
the visible dimension and replica count alone. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

open NearFour (Vec Lifts Freiman Separate)
open Menu (eval cost Offer shifted)
open Cyclic.Orders.Joint.Dilation (Seed Covers)
open Denom.Exact (IBox)

open Cyclic.Orders.Joint.Drift (Space real step)
open NearFour.Slope (Gap)
open NearFour.Metric (Close)

namespace Board.Chosen
variable {p u h r l : ℕ} [Fact (Nat.Prime p)]
  {B : Board p ℝ u h} (Q : Chosen B r l)

set_option maxHeartbeats 1800000 in
theorem box201 {k d : ℕ} {X : Type}
    (z : Point (ZMod p)) (hz : Q.D z) (hr : B.length+(B.bits+1)+1 ≤ r)
    (h₁ : k+4 ≤ B.length) (hp : 2^(k+1) ≤ p)
    (hk : d+(k+2) ≤ B.length) (hd : B.count*(B.n+1)+1 ≤ 2^d)
    (x : X → Ends p) (w : X → Ten → ℤ)
    (hw : ∀ j, Letter B.b B.refs.second.X (x j) (w j))
    (S : X → ZMod p → Prop) (hS : ∀ j, eps k ≤ pr (S j))
    (hl : ∀ j b, S j b → ∀ t, Q.D (b,x j t,z.2.2))
    {W : Submodule ℝ (Vec Q.d)} {R : ℝ}
    (hg : Gap Q.U W R)
    (hR : 3*((2:ℝ)^(B.length+(l+1)+1)+(2:ℝ)^d*(2:ℝ)^(B.length+(l+1)+1)) ≤ R) :
    let g := fun j b => Q.C 0 b (Slots (x j) (w j) (fun y => B.refs.row.plane.hidden y z.2.2))
    ∃ (P : X → ZMod p →+ Space Q.U W) (m : ℕ),
      m ≤ B.count*(B.n+1) ∧ (∃ U : Fin m → (ZMod p →+ Space Q.U W),
        ∀ j, IBox (B.b+B.n) U (P j)) ∧
      ∀ j b b', S j b → S j b' →
        Close (step Q.U W) (2^(B.length+(l+1)+1+1))
          (real Q.U W (g j b-g j b')-P j (b-b')) := by
  have h₀ : 4*(2:ℝ)^(B.length+(l+1)+1) ≤ R := by
    have hs : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
    nlinarith only [hR,show (0:ℝ) ≤ 2^(B.length+(l+1)+1) by positivity,hs]
  choose P hP hC using fun j => Q.clock201 hr h₁ hp z.2.2 (x j) (w j) (hw j)
    (S j) (hS j) (hl j) hg h₀
  let v := fun j => B.digits201 z.2.2 (x j) (w j)
  have hv (j i) : (v j i).natAbs ≤ 2^(B.b+B.n) := by
    obtain ⟨c,hc⟩ := Cube.pr_exists ((eps_pos _).trans_le (hS j))
    rcases i with ⟨i,t⟩
    exact (Q.coordinates201 _ _ _ _ (hw j) (hl j c hc) i t).1
  have hsize := B.rank201 z.2.2
  refine ⟨P,_,hsize,Drift.private_box v P hv ?_,hP⟩
  intro J _ hj f a he
  have H : Fintype.card J ≤ 2^d := by omega
  exact Q.linear201 z hz hr hk H (x ∘ f) (w ∘ f) (fun j => hw (f j))
    (S ∘ f) (fun j => hS (f j)) (fun j => hl (f j)) hg
    (le_trans (by gcongr;exact_mod_cast H) hR)
    (P ∘ f) (fun j => hC (f j)) a he

#print axioms box201
end Board.Chosen
end Cyclic.Orders.Joint.Response
end
