import SharpDenomVerticalQ

/-! In the lowest possible output layer every cross term reduces to
a bilinear form. Integrality follows from the given lattice law. -/

noncomputable section
namespace Cyclic.Sharp.Vertical
open Coord
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} (G : Model d)


variable {a b n : ℕ}

theorem cross_bilinear {f : Vec d → Vec d → ℝ} (hf : Cross G.w n f) (hn : n ≤ a+b) :
    ∃ L : Vec (count G a) →ₗ[ℝ] Vec (count G b) →ₗ[ℝ] ℝ,
      ∀ x y, L x y = f (lift G a x) (lift G b y) := by
  induction hf with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | pair i j =>
    refine ⟨LinearMap.mk₂ ℝ (fun x y => lift G a x i * lift G b y j) ?_ ?_ ?_ ?_,
      fun _ _ => rfl⟩
    · intro x y z; simp [add_mul]
    · intro c x y; simp [mul_assoc]
    · intro x y z; simp [mul_add]
    · intro c x y; simp [mul_left_comm]
  | @left k f i h _ | @right k f i h _ =>
    refine ⟨0,fun x y => ?_⟩
    have hk : k < a+b := by have := G.positive i; omega
    dsimp only
    rw [G.cross_vanish h (level_lift G a x) (level_lift G b y) hk,mul_zero]
    rfl
  | scale q _ ih =>
    obtain ⟨L,hL⟩ := ih hn
    exact ⟨(q:ℝ) • L,fun x y => by simp only [LinearMap.smul_apply,smul_eq_mul,hL]⟩
  | add _ _ ih ig =>
    obtain ⟨L,hL⟩ := ih hn
    obtain ⟨M,hM⟩ := ig hn
    exact ⟨L+M,fun x y => by simp only [LinearMap.add_apply,hL,hM]⟩
  | mono h _ ih => exact ih (h.trans hn)

theorem graded_exists (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ L : Vec (count G a) →ₗ[ℝ] Vec (count G b) →ₗ[ℝ] Vec (count G (a+b)),
      ∀ x y, L x y = part G (a+b) (G.mul (lift G a x) (lift G b y)) := by
  have h (i : Fin (count G (a+b))) := cross_bilinear G
    (G.law (place G (a+b) i).val) (a := a) (b := b) (place G (a+b) i).property.le
  choose F hF using h
  let L := LinearMap.mk₂ ℝ (fun x y i => F i x y)
    (by intro x y z; funext i; rw [map_add,LinearMap.add_apply,Pi.add_apply])
    (by intro c x y; funext i; rw [map_smul,LinearMap.smul_apply,Pi.smul_apply])
    (by intro x y z; funext i; rw [map_add,Pi.add_apply])
    (by intro c x y; funext i; rw [map_smul,Pi.smul_apply])
  refine ⟨L,fun x y => ?_⟩
  funext i
  change F i x y = _
  have hi := (place G (a+b) i).property
  rw [hF,part_apply,lift_off G x (by omega),lift_off G y (by omega),add_zero,sub_zero]

def Clinear : Horiz G →ₗ[ℝ] Horiz G →ₗ[ℝ] Middle G :=
  (graded_exists G (le_refl 1) (le_refl 1)).choose

def Dlinear : Horiz G →ₗ[ℝ] Middle G →ₗ[ℝ] Top G :=
  -(graded_exists G (by decide : 1 ≤ 2) (le_refl 1)).choose.flip

def Blinear : Horiz G →ₗ[ℝ] Horiz G →ₗ[ℝ] Middle G :=
  Clinear G - (Clinear G).flip

theorem Clinear_apply (x y : Horiz G) : Clinear G x y = C G x y :=
  (graded_exists G (le_refl 1) (le_refl 1)).choose_spec x y

theorem Dlinear_apply (x : Horiz G) (y : Middle G) : Dlinear G x y = D G x y :=
  congrArg Neg.neg ((graded_exists G (by decide : 1 ≤ 2) (le_refl 1)).choose_spec y x)

theorem Blinear_apply (x y : Horiz G) : Blinear G x y = B G x y := by
  simp only [Blinear,LinearMap.sub_apply,LinearMap.flip_apply,Clinear_apply,B]

theorem C_integral {x y : Horiz G} (hx : integral x) (hy : integral y) :
    integral (C G x y) :=
  integral_part G _ (G.mul_integral (integral_lift G _ hx) (integral_lift G _ hy))

theorem F_integral {x y : Horiz G} (hx : integral x) (hy : integral y) :
    integral (F G x y) :=
  integral_part G _ (G.mul_integral (integral_lift G _ hx) (integral_lift G _ hy))

theorem D_integral {x : Horiz G} {y : Middle G} (hx : integral x) (hy : integral y) :
    integral (D G x y) := by
  rw [D,← zero_sub]
  exact integral_zero.sub (integral_part G _
    (G.mul_integral (integral_lift G _ hy) (integral_lift G _ hx)))

theorem B_integral {x y : Horiz G} (hx : integral x) (hy : integral y) :
    integral (B G x y) := (C_integral G hx hy).sub (C_integral G hy hx)

#print axioms Clinear_apply
#print axioms Dlinear_apply
#print axioms D_integral
end Cyclic.Sharp.Vertical
end
