import OrdersControlMultiForm
import OrdersDescentNPJoint

/-! An integral error in the chosen representative is an orbit lifting
the constant identity. A single product therefore gives exact equality,
including for arbitrary discontinuous representatives. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}

open Interleaved

theorem correct {T : Model m} {X : Type} [AddCommGroup X] {D : ℕ}
    (hD : m+d ≤ D) (hs : T.step = G.step)
    (hT : T.ChartBound ((2:ℝ)^D)) (hG : G.ChartBound ((2:ℝ)^D))
    {y : X → Vec m} (hp : T.Polynomial y) (hy : ∀ x, ‖y x‖ ≤ (2:ℝ)^D)
    {R : Vec m → Vec d} (hR : ∀ i, Bin.Form T (G.w i) (fun u => R u i))
    {r : X → Vec d} (he : ∀ x, G.EquivMod (R (y x)) (r x))
    (hc : ∀ x, ‖G.mul (G.inv (R (y x))) (r x)‖ ≤ (2:ℝ)^D)
    {F : Vec d → ℝ} (hF : Bin.Form G G.step F) :
    NP G.step D (fun x => F (r x)) := by
  let c := fun x => G.mul (G.inv (R (y x))) (r x)
  have hpc : G.Polynomial c := by
    intro a x h
    refine ⟨_,Model.Cube.const G 0,fun w => ?_⟩
    simpa only [Model.EquivMod,Model.inv_zero,Model.zero_mul] using!
      (show integral (c (affine x h w)) from he _)
  let n : Bool → ℕ := fun j => if j then d else m
  let Y : ∀ j, Model (n j) := fun j => Bool.rec (motive := fun j => Model (n j)) T G j
  let u : ∀ j, X → Vec (n j) := fun j => Bool.rec (motive := fun j => X → Vec (n j)) y c j
  let z := fun x => pack Y (fun j => u j x)
  have h₁ : ∀ j, (Y j).step = G.step := by intro j; cases j; exact hs; rfl
  have h₂ : ∀ j, (Y j).ChartBound ((2:ℝ)^D) := by intro j; cases j; exact hT; exact hG
  have h₃ : ∀ j, (Y j).Polynomial (u j) := by intro j; cases j; exact hp; exact hpc
  have h₄ : ∀ j x, ‖u j x‖ ≤ (2:ℝ)^D := by intro j; cases j; exact hy; exact hc
  have hz (x) : ‖z x‖ ≤ (2:ℝ)^D := by
    apply norm_le_of_read Y (by positivity)
    intro j
    unfold z
    rw [read_pack]
    exact h₄ j x
  have hd : dim n ≤ D := by simpa [dim_eq,Fintype.sum_bool,n,add_comm] using hD
  let p := fun v => R (read Y v false)
  let q := fun v => read Y v true
  have hP : ∀ i, Bin.Form (model Y) (G.w i) (fun v => p v i) :=
    fun i => NP.read_form Y false (F := fun t => R t i) (hR i)
  have hQ : ∀ i, Bin.Form (model Y) (G.w i) (fun v => q v i) :=
    fun i => NP.read_form Y true (F := fun t => t i) (Bin.Form.variable_at G i)
  refine ⟨dim n,hd,model Y,common_step Y h₁,chart_bound Y hG.one h₂,
    z,polynomial Y u h₃,hz,fun v => F (G.mul (p v) (q v)),?_,?_⟩
  · exact sub_form (graded (model Y)) (G := G) (p := fun v => G.mul (p v) (q v))
      (PolynomialOps.prod (graded (model Y)) (G := G) (p := p) (q := q) hP hQ) hF
  intro x
  have ep : p (z x) = R (y x) := by unfold p z; rw [read_pack]
  have eq : q (z x) = c x := by unfold q z; rw [read_pack]
  dsimp only
  rw [ep,eq]
  exact congrArg F (G.mul_inv_cancel _ _).symm

#print axioms correct
end Cyclic.Orders.Agreement.Multi
end
