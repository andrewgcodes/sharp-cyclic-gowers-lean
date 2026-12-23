import SharpDenomVerticalLaw
import CoordResolutionForms

/-! Joint rational polynomial dependence on the horizontal variables,
and the one-degree drop after fixing the second argument. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open Coord.Resolution

theorem horizontal_cross {k : ℕ} {f : Vec d → Vec d → ℝ} (hf : Cross G.w k f) :
    Cross (fun _ => 1) k (fun a n : Horiz G => f (s G a) (s G n)) := by
  induction hf with
  | zero => exact .zero
  | pair i j =>
    by_cases hi : G.w i = 1
    · by_cases hj : G.w j = 1
      · rw [hi,hj]
        simp only [s,lift_apply,hi,hj,dif_pos]
        exact .pair _ _
      · simp only [s,lift_off G _ hj,mul_zero]
        exact .zero
    · simp only [s,lift_off G _ hi,zero_mul]
      exact .zero
  | left i _ ih =>
    by_cases hi : G.w i = 1
    · rw [hi]
      simp only [s,lift_apply,hi,dif_pos]
      exact .left _ ih
    · simp only [s,lift_off G _ hi,zero_mul]
      exact .zero
  | right i _ ih =>
    by_cases hi : G.w i = 1
    · rw [hi]
      simp only [s,lift_apply,hi,dif_pos]
      exact .right _ ih
    · simp only [s,lift_off G _ hi,zero_mul]
      exact .zero
  | add _ _ ih ih' => exact ih.add ih'
  | scale q _ ih => exact .scale q ih
  | mono h _ ih => exact .mono h ih

theorem section_cross {k : ℕ} (hk : 1 < k) (i : Fin (count G k)) :
    Cross (fun _ => 1) k
      (fun a n : Horiz G => -part G k (G.mul (s G a) (s G n)) i) := by
  let j := (place G k i).val
  have hj : G.w j = k := (place G k i).property
  have h := horizontal_cross G (G.law j)
  rw [hj] at h
  have hz (a : Horiz G) : s G a j = 0 := lift_off G a (hj.symm ▸ hk.ne')
  have h' := Cross.scale (-1) h
  simp only [hz,add_zero,sub_zero,Rat.cast_neg,Rat.cast_one,neg_one_mul] at h'
  exact h'

theorem w₂_cross (i : Fin (count G 2)) :
    Cross (fun _ => 1) 2 (fun a n => w₂ G a n i) :=
  section_cross G (by decide : 1 < 2) i

theorem w₃_cross (i : Fin (count G 3)) :
    Cross (fun _ => 1) 3 (fun a n => w₃ G a n i) :=
  section_cross G (by decide : 1 < 3) i

theorem left_degree {k : ℕ} {f : Vec d → Vec d → ℝ} (hf : Cross (fun _ => 1) k f)
    (n : Vec d) :
    (k < 2 → ∀ a, f a n = 0) ∧ (k ≤ 2 → Lin (fun a => f a n)) ∧
    (k ≤ 3 → Quad (fun a => f a n)) := by
  have hx (i : Fin d) : Lin (fun a : Vec d => a i) :=
    ⟨axis i 1,fun a => by simp⟩
  induction hf with
  | zero => exact ⟨fun _ _ => rfl,fun _ => .zero,fun _ => .const _⟩
  | pair i j =>
    have h : Lin (fun a : Vec d => a i * n j) := by
      simpa only [mul_comm (n j)] using (hx i).scale (n j)
    exact ⟨by omega,fun _ => h,fun _ => h.quad⟩
  | left i _ ih =>
    refine ⟨fun hl x => ?_,fun hl => ?_,fun hl => (hx i).mul (ih.2.1 (by omega))⟩
    · simp only [ih.1 (by omega),mul_zero]
    · simp only [ih.1 (by omega),mul_zero]
      exact Lin.zero
  | right i _ ih =>
    refine ⟨fun hl x => ?_,fun hl => (ih.2.1 (by omega)).scale _,
      fun hl => (ih.2.2 (by omega)).scale _⟩
    simp only [ih.1 (by omega),mul_zero]
  | scale q _ ih =>
    exact ⟨fun hl x => by simp [ih.1 hl],fun hl => (ih.2.1 hl).scale _,
      fun hl => (ih.2.2 hl).scale _⟩
  | add _ _ ih ig =>
    exact ⟨fun hl x => by simp [ih.1 hl,ig.1 hl],fun hl => (ih.2.1 hl).add (ig.2.1 hl),
      fun hl => (ih.2.2 hl).add (ig.2.2 hl)⟩
  | mono h _ ih =>
    exact ⟨fun hl => ih.1 (by omega),fun hl => ih.2.1 (by omega),fun hl => ih.2.2 (by omega)⟩

theorem w₂_lin (n : Horiz G) (i : Fin (count G 2)) : Lin (fun a => w₂ G a n i) :=
  (left_degree (w₂_cross G i) n).2.1 le_rfl

theorem w₃_quad (n : Horiz G) (i : Fin (count G 3)) : Quad (fun a => w₃ G a n i) :=
  (left_degree (w₃_cross G i) n).2.2 le_rfl

#print axioms w₂_lin
#print axioms w₃_quad

end Cyclic.Sharp.Vertical
end
