import OrdersMixedProjectOutput

/-! The mixed extension with independent dimensions for
the input errors, the tests at each total and the final frozen
list. No identification or padding of these spaces is needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Guide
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

open Ordered (D Row)
open Stencil (boxes)
open Menu (eval)
variable {Y : ZMod p → Vec r} {W : Vec d} {U : Vec m}
open NearFour.PairProof
open NearFour.Three (Small)
variable {B : AxisFamily n Y} {s t : Slot p j}
open Cyclic.Orders.Joint.Mixed (Checks Leaf Family gate twin scale)
open Coefficients (chain tag)
open Ordered (Idx slice)
variable {f : ZMod p → ZMod p → ZMod p → ℝ}
    {j₀ e₀ s₀ α q : ℕ} {P Q R : Tags p j} {o h a : ZMod p}
section
open Ordered (extendCost glue slice_glue)
open Coefficients (chain_bounds tag_bounds)
open NearFour.Slope (Quad alt4)

theorem extend_axes {d₁ : ℕ} {D : Checks n e j b d₁ (Cyclic.Orders.Joint.Mixed.scale q f) Y}
    (G : Frozen D B U) (F : Family j₀ e₀ W f)
    (ht : 1 ≤ j₀) (hq : q ≤ 2^s₀)
    (hl : 4*n ≤ l) (hj : j₀+(j₀+j₀) ≤ l) (hb : 144*b ≤ l)
    (h₁ : j₀+(j₀+j₀)+side n s₀ j₀ e₀ ≤ α) (h₂ : e+8 ≤ α) :
    ∃ g : Row 2 (ZMod p) (Vec B.m), chain (boxes B.m α (Fin.append W U)) 2 (extendCost*l) g ∧
      eps (extendCost*l) ≤ pr (fun a => G.domain a ∧ slice g a = asRow (table G a)) := by
  let X := fun a => asRow (table G a)
  let V := boxes B.m α (Fin.append W U)
  have h₀ : 1 ≤ l := by omega
  have hr (a) (_ : G.domain a) : chain V 1 l (X a) :=
    widen (axis_chain F ht hq B D.P D.Q D.R G.o G.w.1.2 a) U h₀ hj h₁
  have hp : eps l ≤ pr (fun z : ZMod p × ZMod p × ZMod p =>
      G.domain z.1 ∧ G.domain z.2.1 ∧ G.domain z.2.2 ∧ G.domain (z.1+z.2.1-z.2.2) ∧
      tag V 1 l (X z.1 + X z.2.1 - X z.2.2 - X (z.1+z.2.1-z.2.2))) := by
    refine (eps_le hl).trans ((quads G).trans (Cube.pr_mono ?_))
    intro z hz
    obtain ⟨⟨ha,hb',hc,hd⟩,hv⟩ := hz
    exact ⟨ha,hb',hc,hd,tag_of_named (φ:=alt4 (table G) z) hv W h₀ hb h₂⟩
  have t := tag_bounds (H:=ZMod p) V 1
  obtain ⟨Z,hZ,hP,ha,_⟩ := (chain_bounds V 1).extend t h₀ G.domain X hr (t.episodes _ _ hp)
  exact ⟨glue Z,Coefficients.chain_succ.mpr (by simp only [slice_glue];exact ⟨hZ,hP⟩),
    by simpa only [slice_glue] using ha⟩

#print axioms extend_axes
end

end Cyclic.Orders.Joint.Guide
end
