import OrdersTetForm

/-! Comparer discrepancies at two arguments. When the
measured values agree, the difference is an integral kernel
word of controlled length. -/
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


open Denom.Exact (ev)
open NearFour.Anchor (realZ read read_apply)

def Supported (n : ℕ) (U : Fin d → V) (v : Vec d) (x : V) :=
  ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^(2+n)) ∧
    (∀ i, (z i:ℝ) = v i) ∧ ev U z = x

def Killed (n : ℕ) (U : Fin d → V) (v : Vec d) :=
  ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^(3+n)) ∧
    realZ z = v ∧ ev U z = 0

lemma subtract {U : Fin d → V} {x y : Vec d} {a b : V}
    (h : Supported n U x a) (h' : Supported n U y b) (he : a = b) :
    Killed n U (x-y) := by
  obtain ⟨z,hz,hx,h₁⟩ := h
  obtain ⟨w,hw,hy,h₂⟩ := h'
  refine ⟨z-w,fun i => ?_,?_,?_⟩
  · rw [Pi.sub_apply]
    apply (Int.natAbs_sub_le _ _).trans
    rw [show 3+n = (2+n)+1 by omega,pow_succ,mul_two]
    exact Nat.add_le_add (hz i) (hw i)
  · rw [map_sub,show realZ z = x from funext hx,show realZ w = y from funext hy]
  have hv : ev U (z-w) = ev U z - ev U w := by
    simp only [ev,Pi.sub_apply,sub_smul,sum_sub_distrib]
  rw [hv,h₁,h₂,he,sub_self]

#print axioms subtract
end Alternating
end Cyclic.Orders.Joint.Response
end
