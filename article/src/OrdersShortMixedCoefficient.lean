import OrdersShortBracketDefs

/-! Extract the homogeneous part of degree two of the correction in
logarithmic coordinates. Every monomial involving three or more
letters vanishes at zero after removing the common quadratic factor. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Finset Module Cyclic.Sharp.Vertical
open scoped Classical commutatorElement
set_option autoImplicit false
variable {d R S : ℕ} {G : Model d} {D K W : Submodule ℚ (VecQ d)}

namespace BCH
variable {k : ℕ} {w : Fin d → ℕ}

def Quadratic (f : Vec d → Vec d → ℝ) (B : LinearMap.BilinForm ℝ (Vec d)) : Prop :=
  (∀ x y : VecQ d, ∃ a : ℚ, B (realQ x) (realQ y) = a) ∧
    ∀ x y, ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = B x y ∧
      ∀ t : ℝ, f (t • x) (t • y) = t^2 * φ t

lemma cross_quadratic {f} (hf : Cross w k f) : ∃ B, Quadratic f B := by
  induction hf with
  | zero =>
    exact ⟨0,fun _ _ => ⟨0,by simp⟩,fun _ _ => ⟨fun _ => 0,continuous_const,rfl,by simp⟩⟩
  | pair i j =>
    let B : LinearMap.BilinForm ℝ (Vec d) :=
      LinearMap.mk₂ ℝ (fun x y : Vec d => x i*y j)
        (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
        (by intros; simp [mul_add]) (by intros; simp [mul_left_comm])
    refine ⟨B,fun x y => ⟨x i*y j,?_⟩,fun x y =>
      ⟨fun _ => B x y,continuous_const,rfl,?_⟩⟩
    · exact (Rat.cast_mul _ _).symm
    intro t
    change t*x i*(t*y j) = t^2*(x i*y j)
    ring
  | left i _ ih =>
    obtain ⟨B,_,hh⟩ := ih
    refine ⟨0,fun _ _ => ⟨0,by simp⟩,?_⟩
    intro x y
    obtain ⟨φ,hφ,_,he⟩ := hh x y
    refine ⟨fun t => t*x i*φ t,by fun_prop,by simp,?_⟩
    intro t
    simp only [Pi.smul_apply,smul_eq_mul,he]
    ring
  | right i _ ih =>
    obtain ⟨B,_,hh⟩ := ih
    refine ⟨0,fun _ _ => ⟨0,by simp⟩,?_⟩
    intro x y
    obtain ⟨φ,hφ,_,he⟩ := hh x y
    refine ⟨fun t => t*y i*φ t,by fun_prop,by simp,?_⟩
    intro t
    simp only [Pi.smul_apply,smul_eq_mul,he]
    ring
  | scale q _ ih =>
    obtain ⟨B,hr,hh⟩ := ih
    refine ⟨(q:ℝ) • B,?_,?_⟩
    · intro x y
      obtain ⟨a,ha⟩ := hr x y
      exact ⟨q*a,by simp only [LinearMap.smul_apply,smul_eq_mul,ha,Rat.cast_mul]⟩
    intro x y
    obtain ⟨φ,hφ,h₀,he⟩ := hh x y
    refine ⟨fun t => q*φ t,continuous_const.mul hφ,by
      simp only [h₀,LinearMap.smul_apply,smul_eq_mul],?_⟩
    intro t
    simp only [he]
    ring
  | add _ _ ih ig =>
    obtain ⟨A,ha,h⟩ := ih
    obtain ⟨B,hb,g⟩ := ig
    refine ⟨A+B,?_,?_⟩
    · intro x y
      obtain ⟨a,h₁⟩ := ha x y
      obtain ⟨b,h₂⟩ := hb x y
      exact ⟨a+b,by simp only [LinearMap.add_apply,h₁,h₂,Rat.cast_add]⟩
    intro x y
    obtain ⟨φ,hφ,h₀,he⟩ := h x y
    obtain ⟨ψ,hψ,h₁,hf⟩ := g x y
    exact ⟨fun t => φ t+ψ t,hφ.add hψ,by simp only [h₀,h₁,LinearMap.add_apply],
      fun t => by simp only [he,hf,mul_add]⟩
  | mono _ _ ih => exact ih

def assemble (B : Fin d → LinearMap.BilinForm ℝ (Vec d)) : RBracket d :=
  LinearMap.mk₂ ℝ (fun x y : Vec d => fun i => 2 * B i x y)
    (by intros; funext; simp only [map_add,LinearMap.add_apply,Pi.add_apply,mul_add])
    (by intros; funext; simp only [map_smul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]; ring)
    (by intros; funext; simp only [map_add,Pi.add_apply,mul_add])
    (by intros; funext; simp only [map_smul,Pi.smul_apply,smul_eq_mul]; ring)

def Leading (G : Model d) (C : QBracket d) : Prop :=
  ∀ (x y : Vec d) (i : Fin d), ∃ φ : ℝ → ℝ, Continuous φ ∧
    2 * φ 0 = extendC C x y i ∧
    ∀ t : ℝ, G.contracted x y t i - t*(x i + y i) = t^2 * φ t

theorem exists_leading (G : Model d) : ∃ C : QBracket d, Leading G C := by
  choose B hB using fun i => cross_quadratic (G.logMul_law i)
  have hr (x y : VecQ d) : rationalPoint (assemble B (realQ x) (realQ y)) := by
    intro i
    obtain ⟨a,ha⟩ := (hB i).1 x y
    refine ⟨2*a,?_⟩
    change 2*B i (realQ x) (realQ y) = _
    rw [ha,Rat.cast_mul,Rat.cast_ofNat]
  obtain ⟨C,hC⟩ := rational_bracket _ hr
  refine ⟨C,?_⟩
  intro x y i
  obtain ⟨φ,hφ,h₀,he⟩ := (hB i).2 x y
  refine ⟨φ,hφ,by rw [hC,h₀]; rfl,?_⟩
  intro t
  rw [mul_add]
  exact he t

end BCH

def Model.bracketQ (G : Model d) : QBracket d := (BCH.exists_leading G).choose

lemma Model.bracketQ_spec (G : Model d) : BCH.Leading G G.bracketQ :=
  (BCH.exists_leading G).choose_spec

#print axioms BCH.cross_quadratic
#print axioms Model.bracketQ_spec
end Cyclic.Orders.Nil
end
