import OrdersTetKernel

/-! Compare two measured lines. Only equality of their
coarse correction functions and the two exact Freiman
identities are needed. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Menu (eval cost)
open NearFour (Vec Lifts Freiman Separate)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Alternating
variable {p d m n : ℕ} {V : Type} [AddCommGroup V]
  {D : ZMod p → Prop} {u : Point (ZMod p)}


lemma same {a : ℕ} {f g : ZMod p → V} (h : alt4 f u = 0)
    (h' : alt4 g u = 0) (c : ZMod p → V) :
    alt4 (fun t => a • f t - c t) u = alt4 (fun t => a • g t - c t) u := by
  have he (v : ZMod p → V) :
      alt4 (fun t => a • v t - c t) u = a • alt4 v u - alt4 c u := by
    simp only [alt4,smul_add,smul_sub]
    abel
  rw [he,he,h,h']

lemma zero_included {X : ZMod p → Vec d} {Y : ZMod p → Vec m}
    (h : Align.Includes X Y) (hu : alt4 X u = 0) : alt4 Y u = 0 := by
  rw [← value]
  exact h.zero (word u) ((value u _).trans hu)

variable [Module ℝ V] {r s a : ℕ} {P : ZMod p × ZMod p → Prop}
    {q : ZMod p → ZMod p → V} {T : Type} {c : T → T → V} {tag : ZMod p → T}
    (M : Menu.Plane p r s d n P (fun x y => a • q x y - c (tag x) (tag y)))

theorem left {x y : ZMod p} (hx : Quad (fun t => P (t,x)) u)
    (hy : Quad (fun t => P (t,y)) u) (hz : alt4 M.Z u = 0)
    (he : tag x = tag y) (hf : alt4 (fun t => q t x) u = 0)
    (hg : alt4 (fun t => q t y) u = 0) :
    Killed n M.U (alt4 (fun t => M.E t x) u - alt4 (fun t => M.E t y) u) := by
  refine subtract (along_left M x hx hz) (along_left M y hy hz) ?_
  rw [he]
  exact same hf hg (fun t => c (tag t) (tag y))

theorem right {x y : ZMod p} (hx : Quad (fun t => P (x,t)) u)
    (hy : Quad (fun t => P (y,t)) u) (hz : alt4 M.Y u = 0)
    (he : tag x = tag y) (hf : alt4 (q x) u = 0) (hg : alt4 (q y) u = 0) :
    Killed n M.U (alt4 (M.E x) u - alt4 (M.E y) u) := by
  refine subtract (along_right M x hx hz) (along_right M y hy hz) ?_
  rw [he]
  exact same hf hg (fun t => c (tag y) (tag t))

#print axioms left
#print axioms right
end Alternating
end Cyclic.Orders.Joint.Response
end
