import OrdersArrayLiftFiltered

/-! Subtract two mixed terms with a common right
argument. The difference gains the full filtration
level of that right argument. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {l : ℕ} {f g : Sample m → ℝ}
variable {X X' Y : Sample m → Vec d}


lemma Depth.congr (h : Depth i k f) (he : ∀ z, f z = g z) : Depth i k g :=
  (funext he) ▸ h

lemma cross_change {F : Vec d → Vec d → ℝ} (h : Cross w k F)
    (hx : Filtered w 0 X) (hx' : Filtered w 0 X') (hy : Filtered w j Y)
    (hd : Filtered w i (fun z => X z - X' z)) :
    Depth (i+j) k (fun z => F (X z) (Y z) - F (X' z) (Y z)) := by
  induction h with
  | zero => simp only [sub_self]; exact Depth.zero _ _
  | pair a b =>
    exact ((hd a).mul (hy b)).congr fun z => by simp only [Pi.sub_apply,sub_mul]
  | @left l F a h ih =>
    have hp : Depth j l (fun z => F (X z) (Y z)) := by
      simpa only [zero_add] using cross_depth h hx hy
    have hq : Depth (i+j) (w a+l) (fun z => X' z a * (F (X z) (Y z) - F (X' z) (Y z))) := by
      simpa only [zero_add] using (hx' a).mul ih
    exact (((hd a).mul hp).add hq).congr fun z => by simp only [Pi.sub_apply]; ring
  | right a _ ih =>
    have hc := ((hy a).weaken (Nat.zero_le j) le_rfl).mul ih
    rw [zero_add] at hc
    exact hc.congr fun z => mul_sub _ _ _
  | scale q _ ih => exact (ih.scale (q:ℝ)).congr fun z => mul_sub _ _ _
  | add _ _ ih ig => exact (ih.add ig).congr fun z => by ring
  | mono h _ ih => exact ih.weaken le_rfl h

theorem right_change (G : Model d) (hx : Filtered G.w 0 X) (hx' : Filtered G.w 0 X')
    (hy : Filtered G.w 0 Y) (hd : Filtered G.w i (fun z => X z - X' z)) :
    Filtered G.w i (fun z => G.mul (X z) (Y z) - G.mul (X' z) (Y z)) := by
  intro a
  have hh := cross_change (G.law a) hx hx' hy hd
  rw [Nat.add_zero] at hh
  exact (hh.add (hd a)).congr fun z => by simp only [Pi.sub_apply]; ring

#print axioms Depth.congr
#print axioms cross_change
#print axioms right_change

end Cyclic.Orders.Joint.ArrayLift
end
