import OrdersStarHidden

/-! Tag only the difference from one distinguished endpoint.
The common shift can vary freely and cancels against a zero
ordinary word. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {I J : Type} [Fintype I] [Fintype J] {p n k : ℕ} [Fact (Nat.Prime p)]

def difference (X : ZMod p → I → ℝ) (j₀ : J) (u : J → ZMod p → ℤ) (ji : J × I) :=
  (eval X (u ji.1) - eval X (u j₀)) ji.2

theorem visible_price {A : J → ZMod p → Prop}
    (u : ∀ t : ZMod p, ∀ j, Walk (A j) k t)
    (X : ZMod p → I → ℝ) (j₀ : J) {a : I → ZMod p} (hx : RegularLift X a)
    (hb : ∀ z, Bounded n (X z)) :
    Price ((k+n+1+2)*(Fintype.card J*Fintype.card I)) (fun t s =>
      ∀ j, eval X (u t j).coeff - eval X (u s j).coeff =
        eval X (u t j₀).coeff - eval X (u s j₀).coeff) := by
  let Z := fun t j => eval X (u t j).coeff
  let g := fun t => difference X j₀ (fun j => (u t j).coeff)
  have hZ (t j) : Bounded (k+n) (Z t j) :=
    eval_bounded (fun z _ => hb z) (u t j).bound
  have hg (t) : Bounded (k+n+1) (g t) :=
    fun ji => ((hZ t ji.1).sub (hZ t j₀)) ji.2
  have hr (t j) : Reads a (Z t j) t := by
    have h := hx.word _ (u t j).zero id
    rw [(u t j).displacement,Function.comp_id] at h
    exact h
  have hi (t) : Integral (g t) := by
    rintro ⟨j,i⟩
    have H := (hr t j).sub (hr t j₀)
    rw [sub_self] at H
    exact H.zero i
  have H := bounded_price g hg
  rw [Fintype.card_prod] at H
  apply H.weaken le_rfl
  intro t s h j
  have e := h ((hi t).sub (hi s))
  funext i
  have he := congrFun e (j,i)
  simp only [g,difference,Pi.sub_apply] at he
  simp only [Pi.sub_apply]
  linarith only [he]

#print axioms visible_price
end Cyclic.Orders.Joint.Menu
end
