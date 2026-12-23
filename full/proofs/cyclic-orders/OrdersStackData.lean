import OrdersStackFreeze

/-! Represent the joint tests and their acceptance
domain as data, with no dependence of the fixed tests on the
sampled word or input. -/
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



variable [AddCommGroup H] {f : I → H → ℝ} (F : Family n W e f)

structure Data (n m : ℕ) (W : Fin d → ℝ) (e : ℕ) (f : I → H → ℝ)
    (F : Family n W e f) (K : ℕ) where
  a : Fin 9 → I
  c : Fin 9 → Idx n
  S : I → Prop
  tag : I → H → Mark n
  r : ℕ
  U : Fin r → ℝ
  rank : r ≤ K
  pop : eps (1+n*9) ≤ pr S
  fixed : ∀ x, S x → key F a x = c
  test : ∀ x, S x → Holds n m W U f a (fun j => F.P (c j)) x (tag x)

def Success (n m : ℕ) (W : Fin d → ℝ) (U : Fin r → ℝ) (q : I → H → ℝ)
    (a : Fin 9 → I) :=
  ∀ v, (∀ i, ∃ (w : H → ℤ) (y : ℝ), cost w ≤ 2^m ∧ IBox m W y ∧
    eval (q (a i)) w + y = v) → IBox n U v

def joint (a : Fin 9 → I) (j : I → H → Idx (Wide.tags n))
    (x : I) (y : H) : Mark n :=
  fun i => (F.label x (others a x i) y,j (others a x i) y)

omit [Fintype I] in
theorem use_row (a : Fin 9 → I) (x : I) (c : Fin 9 → Idx n) (hc : key F a x = c)
    (g : I → Idx (Wide.tags n) → ℝ) (j : I → H → Idx (Wide.tags n))
    (hk : m+1+(n+e)+1 ≤ k)
    (hs : Success n k W U (fun i y => f i y - g i (j i y)) (others a x)) :
    Holds n m W U f a (fun i => F.P (c i)) x (joint F a j x) := by
  intro w hv hw htest
  apply hs
  intro i
  let b := others a x i
  have hh : x+b = a i := by change x + (a i - x) = _;abel
  have hd : F.id x b = c i := congrFun hc i
  apply read F x b w hw (hv.mono fun y z hy => congrArg Prod.fst (congrFun hy i))
    (g b) (j b) (hv.mono fun y z hy => congrArg Prod.snd (congrFun hy i)) _ _ hk
  · rw [hh];exact (htest i).1
  rw [hd];exact (htest i).2

#print axioms use_row
end Cyclic.Orders.Joint.Stack
end
