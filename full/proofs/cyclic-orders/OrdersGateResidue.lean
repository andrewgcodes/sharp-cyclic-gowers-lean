import OrdersGateRescale

/-! Choose bounded centered representatives at every
position. These preserve each dual coordinate modulo one. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gate
open Finset Module
open Sharp (Z eps)
open Menu (eval cost)
open NearFour (Vec)
open NearFour.Anchor (realZ realZ_bound box mem_box read read_apply)
open NearFour.Metric (quotient quot_int extend_of_kernel)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {d r k a : ℕ} {B : Fin d → G}

open Test (Tests Sparse horizon)
variable {I W : Type} [Fintype I] [Fintype W] [Nonempty W]
  {m q J s n : ℕ} {A : I → Z m} {z : W → I} {o : I}
  {F : I → G} {u : (I → ℤ) → Z d}
namespace Frame
variable (P : Frame B r a)

def center (x : ℝ) := x - (round x : ℝ)

omit [Fintype I] in
theorem centered (L : G →+ UnitAddCircle) (F : I → G) (hf : F o = 0) :
    ∃ f : I → ℝ, f o = 0 ∧ (∀ j, |f j| ≤ 1) ∧ ∀ j, quotient (f j) = L (F j) := by
  obtain ⟨g,hg,he⟩ := Test.choose_real (fun j => L (F j)) (o:=o) (by rw [hf,map_zero])
  refine ⟨fun j => center (g j),by simp [center,hg],fun j => ?_,fun j => ?_⟩
  · exact (abs_sub_round _).trans (by norm_num)
  change quotient (g j - round (g j)) = L (F j)
  rw [map_sub,quot_int,sub_zero,he]

theorem residue (F : I → G) (hf : F o = 0) :
    ∃ f : Fin r → I → ℝ, (∀ i, f i o = 0) ∧ (∀ i j, |f i j| ≤ 1) ∧
      ∀ i (w : I → ℤ) (x : Z d), eval F w = read B x →
        quotient (eval (f i) w) = quotient (P.c (realZ x) i) := by
  choose L hL using P.character
  choose f hf₁ hf₂ hf₃ using fun i => centered (L i) F hf
  refine ⟨f,hf₁,hf₂,?_⟩
  intro i w x hx
  rw [← Menu.eval_map]
  simp only [hf₃,Menu.eval_map,hx,hL]

#print axioms residue
end Frame
end Cyclic.Orders.Joint.Gate
end
