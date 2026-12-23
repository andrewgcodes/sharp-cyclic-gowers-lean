import OrdersReplicasAdjust

/-! Use the same reference triple and the same original
word at the end, even when the three live words are different.
All remaining discrepancies use a single enlarged generator list. -/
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

variable {z x : Trio I} {s : I × I} {k' : Formal H}

def key (F : Family n W e f) (s : I × I) (x : Trio I) :=
  (F.id x.1 s.1,F.id x.2.1 s.2,F.id x.2.2 (-(s.1+s.2)))

def Shared (x : Trio I) (s : I × I) (i : Formal H) :=
  Ref D x.1 s.1 i ∧ Ref D x.2.1 s.2 i ∧ Ref D x.2.2 (-(s.1+s.2)) i ∧
  admissible F x i ∧ admissible F (move x s) i

lemma match_self (i : Formal H) : matchAt D i i := by
  intro j
  rw [sub_self,Formal.eval_zero,Formal.eval_zero]
  exact ⟨IBox.zero _ _,IBox.zero _ _⟩

set_option maxHeartbeats 2900000 in
theorem compare {c : Colour n} (h₀ : l+1 ≤ m) (hz : selected D c z) (hs : selected D c (move z s))
    (hc : key F s x = key F s z)
    (vi : i.Valid (F.label x.1 s.1) ∧ Shared D z s i)
    (vj : j.Valid (F.label x.2.1 s.2) ∧ Shared D z s j)
    (vk : k'.Valid (F.label x.2.2 (-(s.1+s.2))) ∧ Shared D z s k')
    (li : i.length ≤ 2^l) (lj : j.length ≤ 2^l) (lk : k'.length ≤ 2^l)
    (ej : matchAt D j i) (ek : matchAt D k' i) :
    IBox (l+1+(n+e)+4) (Fin.append W D.U) (pay x i j k' f - pay (move x s) i j k' f) := by
  obtain ⟨ha,hb,hc'⟩ := hz.1
  obtain ⟨ht,hu,hv⟩ := hs.1
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hc
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
  have hi := adjust D h₀ vi.2.1 vi.2.1 li li ha ht (match_self D i) h₁ vi.1
  have hj := adjust D h₀ vj.2.2.1 vi.2.2.1 lj li hb hu ej h₂ vj.1
  have hk := adjust D h₀ vk.2.2.2.1 vi.2.2.2.1 lk li hc' hv ek h₃ vk.1
  have hd := box_add (box_add hi hj) (hk.mono (Nat.le_succ _))
  have hq := subtract hz.2 hs.2 (Drop.move_total z s).symm li vi.2.2.2.2.1 vi.2.2.2.2.2
  have ha' := hq.append (IBox.zero D.U _)
  rw [add_zero] at ha'
  have hh := box_add hd (ha'.mono (Nat.le_succ _))
  simp only [changeAt,pay,move] at hh ⊢
  convert hh using 1
  abel

#print axioms compare
end Cyclic.Orders.Joint.Replicas
end
