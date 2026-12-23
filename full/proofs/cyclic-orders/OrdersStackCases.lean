import OrdersStackMass

/-! The first comparison uses a tuple of nine ordinary
rows and nine defect prototypes, fixed before the live row or word.
A single tag is retained on the argument of each row. -/
noncomputable section
namespace Cyclic.Orders.Joint.Stack
open Finset
open Denom.Exact (IBox)
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Menu (eval cost)
open NearFour (Formal)
open NearFour.Exact.Spectral (boxBalls)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H I : Type} [Fintype H] [Fintype I] [AddCommGroup I]
   {l n k d r e A m : ℕ} {W : Fin d → ℝ} {U : Fin r → ℝ}



structure Family (n : ℕ) (W : Fin d → ℝ) (e : ℕ) (f : I → H → ℝ)
    [AddCommGroup H] where
  regular : ∀ a, Walks.Palette n (boxBalls e W) (f a)
  P : Idx n → H → ℝ
  reg : ∀ i, Walks.Palette n (boxBalls e W) (P i)
  id : I → I → Idx n
  label : I → I → H → Idx n
  value : I → I → Idx n → ℝ
  defect : ∀ a b x, IBox (n+e) W (f a x + f b x - f (a+b) x -
    P (id a b) x - value a b (label a b x))

abbrev Mark (n : ℕ) := Fin 9 → Idx n × Idx (Wide.tags n)

lemma marks (hn : 1 ≤ n) : Fintype.card (Mark n) ≤ 2^(90045*n) := by
  unfold Mark
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    ← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold Wide.tags
  omega

def Test (W : Fin d → ℝ) (m : ℕ) (f : I → H → ℝ) (a : Fin 9 → I)
    (P : Fin 9 → H → ℝ) (w : Formal H) :=
  ∀ j, IBox m W (w.eval (f (a j))) ∧ IBox m W (w.eval (P j))

def Holds (n m : ℕ) (W : Fin d → ℝ) (U : Fin r → ℝ)
    (f : I → H → ℝ) (a : Fin 9 → I) (P : Fin 9 → H → ℝ) (x : I) (tag : H → Mark n) :=
  ∀ w : Formal H, w.Valid tag → w.length ≤ 2^m → Test W m f a P w → IBox n U (w.eval (f x))

#print axioms marks
end Cyclic.Orders.Joint.Stack
end
