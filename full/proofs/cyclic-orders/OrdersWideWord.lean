import OrdersWideRow

/-! The same two lists work for all signed short
words, keeping the error extension independent of the row. -/
noncomputable section
namespace Cyclic.Orders.Joint.Wide
open Finset
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {t b n A d d₀ : ℕ}


open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (ev enum)
open Ordered (Idx)
open Walks (factor₀ side radius₀ Palette)
open Menu (eval cost)
variable {m e k l : ℕ} {H I : Type} [AddCommGroup H] [Fintype H]
    [Fintype I] [Nonempty I] {P : Fin d → ℝ} {W : Fin d₀ → ℝ}

omit [AddCommGroup H] in
lemma grouped {f : H → ℝ} (h : ∀ x, IBox n P (f x)) {w : H → ℤ} (hw : cost w ≤ 2^k) :
    IBox (k+n) P (eval f w) := by
  choose z hz he using h
  refine ⟨_,Corners.eval_bound hz hw,?_⟩
  let L := (Anchor.read P).toAddMonoidHom
  have hh : f = fun i => L (z i) := funext fun i => (he i).trans (Anchor.read_apply P _).symm
  rw [hh,Menu.eval_map]
  exact Anchor.read_apply P _

omit [AddCommGroup H] in
theorem evaluate {f : H → ℝ} (hf : ∀ x, Pair P W m e (f x))
    {w : H → ℤ} (hw : cost w ≤ 2^k) :
    Pair P W (k+m) (k+e) (eval f w) := by
  choose x y hx hy he using hf
  refine ⟨_,_,grouped hx hw,grouped hy hw,?_⟩
  have hf' : f = fun i => x i + y i := funext fun i => (he i).symm
  simp only [hf',eval,smul_add,sum_add_distrib]

theorem allowance {x y : ℝ} (hx : Pair P W m e x) (hy : IBox k W y)
    (hm : m ≤ n) (he : e+1 ≤ n) (hk : k+1 ≤ n) : Pair P W n n (x+y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hx
  refine ⟨u,v+y,hu.mono hm,?_,(add_assoc u v y).symm⟩
  exact (Three.box_add (hv.mono (le_max_left e k)) (hy.mono (le_max_right e k))).mono (by omega)

#print axioms evaluate
#print axioms allowance
end Cyclic.Orders.Joint.Wide
end
