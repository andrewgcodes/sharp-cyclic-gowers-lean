import OrdersReplicasTotals

/-! Move a signed word to the common reference.
The two fixed tests need agree only up to the original integer
progression. The first comparison supplies the extra list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Replicas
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

open Cyclic.Orders.NearFour
open Cyclic.Orders.Joint.Stack (Family Data Mark)
open Drop (Trio total move)
variable [AddCommGroup H]
  {f : I → H → ℝ} {F : Family n W e f} {K : ℕ}
  (D : Data n m W e f F K)


open NearFour.Three (box_add box_sub)
open NearFour.Formal (Valid eval_sub eval_sub_fun eval_add_fun)
variable {a b h : I} {i j : Formal H}

def changeAt (f : I → H → ℝ) (a h : I) (i : Formal H) :=
  i.eval (f a) - i.eval (f (a+h))

def Ref (a h : I) (i : Formal H) := i.Valid (D.tag a) ∧ i.Valid (D.tag (a+h)) ∧
    i.Valid (F.label a h)

def matchAt (i j : Formal H) :=
  Stack.Test W m f D.a (fun v => F.P (D.c v)) (i-j)

lemma move_word (h₀ : l+1 ≤ m) (hv : Ref D b h i) (hv' : Ref D b h j)
    (hi : i.length ≤ 2^l) (hj : j.length ≤ 2^l)
    (hb : D.S b) (hh : D.S (b+h)) (he : matchAt D i j) :
    IBox (n+1) D.U (changeAt f b h i-changeAt f b h j) := by
  have hlen : (i-j).length ≤ 2^m :=
    (Formal.length_sub i j).trans ((Nat.add_le_add hi hj).trans
      (by rw [← mul_two,← pow_succ];exact Nat.pow_le_pow_right (by decide) h₀))
  have h₁ := D.test _ hb (i-j) (hv.1.sub hv'.1) hlen he
  have h₂ := D.test _ hh (i-j) (hv.2.1.sub hv'.2.1) hlen he
  have hw := box_sub h₁ h₂
  rwa [eval_sub,eval_sub,sub_sub_sub_comm] at hw

lemma adjust (h₀ : l+1 ≤ m) (hv : Ref D b h i) (hv' : Ref D b h j)
    (hi : i.length ≤ 2^l) (hj : j.length ≤ 2^l)
    (hb : D.S b) (hh : D.S (b+h)) (he : matchAt D i j)
    (hc : F.id a h = F.id b h) (ha : i.Valid (F.label a h)) :
    IBox (l+1+(n+e)+1) (Fin.append W D.U) (changeAt f a h i-changeAt f b h j) := by
  have h₁ := Stack.charge F a h i hi ha
  have h₂ := Stack.charge F b h i hi hv.2.2
  rw [hc] at h₁
  have h₃ := (box_sub h₁ h₂).append ((move_word D h₀ hv hv' hi hj hb hh he).mono (by omega))
  unfold changeAt at h₃ ⊢
  convert h₃ using 1
  abel

#print axioms move_word
#print axioms adjust
end Cyclic.Orders.Joint.Replicas
end
