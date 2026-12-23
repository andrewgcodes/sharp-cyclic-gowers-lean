import OrdersCornerWordSection

/-! Replace every generator and every label in a
signed combination by its real representative. The length
of the signed word controls the cost. -/
noncomputable section
namespace Cyclic.Orders.Joint.Corners
open Finset
open Coefficients.Grid (grid Product)
open Cube (pr)
open Menu (eval cost)
open NearFour.Metric (Close)
open Denom.Exact (ev IBox)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s k d m n : ℕ} {I H V E : Type}
  [AddCommGroup H] [AddCommGroup V] [NormedAddCommGroup E]



open NearFour (Vec)
open NearFour.Slope (read Gap)
open Joint.Drift (step real Space project)
variable {r a b L : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)}

theorem word [Fintype I] (f : I → Space U W) {w : I → ℤ} (hw : cost w ≤ 2^k) :
    Close (step U W) (2^k) (eval f w - real U W (eval (scalar ∘ f) w)) := by
  choose z hz he using fun i => residual (f i)
  refine ⟨eval z w,?_,?_⟩
  · simpa only [Nat.add_zero] using norm_bound (m:=0) (z:=z)
      (fun i => by simpa only [pow_zero] using hz i) hw
  rw [← Menu.eval_map]
  simp only [he,Menu.eval_sub]
  exact congrArg (fun x => eval f w - x) (Menu.eval_map (real U W) (scalar ∘ f) w)

theorem alternating (f : Word s → Space U W) :
    Close (step U W) (2^s) (alt f - real U W (alt (scalar ∘ f))) := by
  change Close _ _ (eval f (fun i => (-1:ℤ)^i.card) -
    real U W (eval (scalar ∘ f) (fun i => (-1:ℤ)^i.card)))
  apply word
  simp [cost,Int.natAbs_pow,Word,Fintype.card_finset]

theorem generators (P : Fin d → Space U W) (hd : d ≤ 2^a)
    {z : Fin d → ℤ} (hz : ∀ j, (z j).natAbs ≤ 2^n) :
    Close (step U W) (2^(a+n)) (ev P z - real U W (ev (scalar ∘ P) z)) := by
  apply word (w:=z)
  apply (Finset.sum_le_sum (s:=univ) (fun j _ => hz j)).trans
  rw [pow_add,Finset.sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ hd

#print axioms alternating
#print axioms generators
end Cyclic.Orders.Joint.Corners
end
