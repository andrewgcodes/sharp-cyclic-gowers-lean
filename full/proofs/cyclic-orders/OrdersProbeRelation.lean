import OrdersProbeNet
import OrdersProbeTriple

/-! A bounded integral relation is read at two reference labels.
The same scalar coefficients are used on the global clocks, so
the aggregate is small at the reference difference. -/
noncomputable section
namespace Cyclic.Orders.Joint.Probe
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec)
open NearFour.Metric (Close)
open Cyclic.Orders.Joint.Drift (Space step real)
open Denom.Exact (IBox)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r n l : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {D : ℝ}
open Menu (eval cost)
variable {J : Type} [Fintype J]

lemma close_eval (f : J → Space U W) (w : J → ℤ)
    (h : ∀ j, Close (step U W) D (f j)) :
    Close (step U W) (cost w*D) (eval f w) := by
  unfold Close at h
  choose z hz he using h
  refine ⟨eval z w,?_,by simp only [eval,map_sum,map_zsmul,he]⟩
  unfold eval
  apply (norm_sum_le _ _).trans
  rw [cost,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro j _
  apply (norm_zsmul_le _ _).trans
  rw [Int.norm_eq_abs]
  apply mul_le_mul _ (hz j) (norm_nonneg _) (Nat.cast_nonneg _)
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

lemma evaluate (P : J → ZMod p →+ Space U W) (w : J → ℤ) (t : ZMod p) :
    (eval P w) t = eval (fun j => P j t) w := by
  rw [eval,AddMonoidHom.finsetSum_apply]
  rfl

lemma compare (P : J → ZMod p →+ Space U W) (w : J → ℤ)
    (f g : J → ℝ) (t : ZMod p)
    (hf : IBox n U (eval f w)) (hg : IBox n U (eval g w))
    (h : ∀ j, Close (step U W) D (real U W (f j-g j)-P j t)) :
    Close (step U W) (2^(n+1)+cost w*D) ((eval P w) t) := by
  have he := close_eval _ w h
  rw [Menu.eval_sub,Menu.eval_map,Menu.eval_sub] at he
  have hb := (Drift.box_close (hf.sub hg) W).add he.neg
  rw [← sub_eq_add_neg,sub_sub_cancel,← evaluate] at hb
  exact hb

namespace Check
open Cyclic.Orders.Joint.Response (Board)
variable {u h B l d : ℕ} [Fact (Nat.Prime p)]
  {A : Board p ℝ u h} (Q : A.Chosen B l)

theorem relation {W' : Submodule ℝ (Vec Q.d)} (i : Fin 3) (z z' : Response.Point (ZMod p)) (hz : Q.D z) (hz' : Q.D z')
    (e : J → Fin A.count → ℝ) (w : J → ℤ) (P : J → ZMod p →+ Space Q.U W')
    (hd : d+A.bits ≤ B) (hw : cost w ≤ 2^d) (he : eval e w = 0)
    (h₁ : ∀ j, A.eligible i (Board.label i z) (e j))
    (h₂ : ∀ j, A.eligible i (Board.label i z') (e j))
    (hP : ∀ j, Close (step Q.U W') D
      (real Q.U W' (Q.C i (Board.label i z) (e j)-Q.C i (Board.label i z') (e j)) -
        P j (Board.label i z-Board.label i z'))) :
    Close (step Q.U W') (2^(l+1)+cost w*D)
      ((eval P w) (Board.label i z-Board.label i z')) :=
  compare P w (Q.C i (Board.label i z) ∘ e) (Q.C i (Board.label i z') ∘ e) _
    (Q.relation i _ ⟨z,hz,rfl⟩ w e hd hw (fun j _ => h₁ j) he)
    (Q.relation i _ ⟨z',hz',rfl⟩ w e hd hw (fun j _ => h₂ j) he)
    hP

#print axioms relation
end Check
end Cyclic.Orders.Joint.Probe
end
