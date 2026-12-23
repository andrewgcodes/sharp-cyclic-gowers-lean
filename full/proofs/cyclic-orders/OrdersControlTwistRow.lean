import OrdersControlTwist
import OrdersGowersPure

/-!
# The two lifted arguments of the row and the resulting rank cut

The row uses the shifted value first and conjugates the base value.
The sign of the phase therefore restores the product in the original
group order, with the new direction preceding the base direction.
-/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (Z Torus Ext eps haar)
open Sharp.Vertical Module MeasureTheory Slice
open scoped ComplexConjugate
set_option autoImplicit false
variable {d r m : ℕ} {G : Model d} {U N : Submodule ℚ (VecQ d)}

namespace Frame
variable (A : Frame G N r) (χ : Z r) (u : Columns G U m) (hU : G.CommInto U U N)
  (F : G.Readout) (q : Vec d)

include hU in
theorem row_lift (h x : Vec m) :
    Sharp.Twist.derivative (A.slicePhase χ u) (sample u (A.mode F χ) q) h x =
      A.mode F χ (G.project (G.mul q (G.mul (lifted u h) (lifted u x)))) *
      conj (A.mode F χ (G.project (G.mul q (lifted u x)))) := by
  let z := (1/2:ℝ) • G.log (G.comm (lifted u h) (lifted u x))
  have hz := hU _ _ (log_lifted u h) (log_lifted u x)
  have hz' : z ∈ realSpace N := (realSpace N).smul_mem _ hz
  have he : G.mul (lifted u h) (lifted u x) =
      G.mul (G.exp (extendQ u.φ (x+h))) (G.exp z) := by
    rw [add_comm x h,map_add]
    exact G.central_bch (x := extendQ u.φ h) (y := extendQ u.φ x)
      (fun w => A.central w _ hz) rfl
  have hp : -A.slicePhase χ u h x = A.βReal χ z := by
    rw [slicePhase,A.sliceForm_comm χ u hU]
    unfold z
    rw [map_smul,smul_eq_mul]
    ring
  rw [Sharp.Twist.derivative,he,← G.assoc, A.central _ _ hz',← G.leftAction_project,
    A.mode_exp F χ hz',hp]
  rfl

include hU in
theorem row_torus (h x : Torus m) :
    Sharp.Twist.row (A.slicePhase χ u) (sample u (A.mode F χ) q) h x =
      A.mode F χ (G.project (G.mul q (G.mul (lifted u (Ext.rep h)) (lifted u (Ext.rep x))))) *
      conj (A.mode F χ (G.project (G.mul q (lifted u (Ext.rep x))))) :=
  A.row_lift χ u hU F q _ _

end Frame

theorem slice_rank (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n d r m : ℕ} {G : Model d} {U N : Submodule ℚ (VecQ d)},
      2 ≤ n → ∀ (A : Frame G N r) (χ : Z r) (u : Columns G U m), G.CommInto U U N →
      ∀ F : G.Readout, (∀ z, ‖A.mode F χ z‖ ≤ 1) → ∀ q : Vec d,
      eps n ≤ (∫ a, ‖Toral.avg (haar m) k (Sharp.Twist.row (A.slicePhase χ u)
        (sample u (A.mode F χ) q) a)‖ ∂haar m) →
      ∃ U' ≤ U, finrank ℚ (VecQ d ⧸ U') ≤ finrank ℚ (VecQ d ⧸ U) + C*n^C ∧
        G.CommInto U' U (A.ker χ) := by
  obtain ⟨C,hC,h⟩ := pure_rank k hk
  refine ⟨C,hC,?_⟩
  intro n d r m G U N hn A χ u hU F hb q he
  have hne : ∃ z, A.mode F χ z ≠ 0 := by
    by_contra! hz
    have hrow (a x : Torus m) :
        Sharp.Twist.row (A.slicePhase χ u) (sample u (A.mode F χ) q) a x = 0 := by
      rw [A.row_torus χ u hU,hz,zero_mul]
    have hcube (a : Torus m) (b : Toral.Args k (Torus m)) (x : Torus m) :
        Gowers.cube (fun _ => Sharp.Twist.row (A.slicePhase χ u) (sample u (A.mode F χ) q) a)
          b x = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ ∅)
      simp [hrow,Gowers.twist]
    simp [Toral.avg,hcube] at he
    exact (show 0 < eps n by unfold eps;positivity).not_ge he
  obtain ⟨M,_,hc,U',hle,hd,hcomm⟩ := A.twist_explicit χ u hU F hne
  have hr := h hn (hc q) (fun _ => hb _) he
  exact ⟨U',hle,hd.trans (Nat.add_le_add_left hr _),hcomm⟩

#print axioms Frame.row_torus
#print axioms slice_rank
end Cyclic.Orders.Nil
