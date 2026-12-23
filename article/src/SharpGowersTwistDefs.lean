import SharpGowersTwistAction
import SharpCoordExtDefs

/-! Parameter group, twisted cube average and matrix coefficients. -/

noncomputable section
open MeasureTheory Filter UnitAddTorus Finset
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace Matrix
namespace Cyclic.Sharp.Twist
set_option autoImplicit false

variable {d : ℕ} {M : IMat d} {B : Vec d → Vec d → ℝ}
variable {θ : Z d → ℂ} {f g : Vec d → ℂ}


def normSq (f : Vec d → ℂ) : ℝ := ∫ x, ‖f (Ext.rep x)‖^2 ∂haar d

def cubeMean (f : Vec d → ℂ) : ℂ :=
  ∫ h, ∫ a, ∫ b, ∫ x,
    Gowers.cube (fun _ : Finset (Fin 3) => f) ![Ext.rep h,Ext.rep a,Ext.rep b] (Ext.rep x)
    ∂haar d ∂haar d ∂haar d ∂haar d

def shifted (B : Vec d → Vec d → ℝ) (s : Ext M) (f : Vec d → ℂ) :=
  action B (Ext.rep s.base) s.label f

def pair (g f : Vec d → ℂ) :=
  ∫ x, conj (g (Ext.rep x)) * f (Ext.rep x) ∂haar d

def weight (B : Vec d → Vec d → ℝ) (f : Vec d → ℂ) (s : Ext M) :=
  ‖pair (shifted B s f) f‖^2

def derivative (B : Vec d → Vec d → ℝ) (f : Vec d → ℂ) (h x : Vec d) :=
  Gowers.e (-B h x) * f (x+h) * conj (f x)

def row (B : Vec d → Vec d → ℝ) (f : Vec d → ℂ) (h x : Torus d) :=
  derivative B f (Ext.rep h) (Ext.rep x)

def moment (B : Vec d → Vec d → ℝ) (f : Vec d → ℂ) (h : Torus d) : ℝ :=
  ∫ a, ‖∫ x, conj (row B f h x) * row B f h (x+a) ∂haar d‖^2 ∂haar d

theorem carry_vec (x y : Torus d) :
    Ext.rep (x+y) + castZ (Ext.carry x y) = Ext.rep x + Ext.rep y := by
  funext i
  rw [Pi.add_apply,castZ, Ext.carry_eq,Pi.add_apply]
  abel

theorem Periodic.add {α : Type} {v : Vec d → α} (h : Periodic v) (x y : Torus d) :
    v (Ext.rep x + Ext.rep y) = v (Ext.rep (x+y)) := by
  rw [← carry_vec,h _ _]

theorem Periodic.drop {α : Type} {v : Vec d → α} (h : Periodic v) (x : Vec d) :
    v (Ext.rep (Ext.torus x)) = v x := by
  have he : Ext.rep (Ext.torus x) + castZ (Ext.floorTuple x) = x := by
    funext i
    rw [Pi.add_apply, Ext.rep_torus,castZ,sub_add_cancel]
  exact (h _ (Ext.floorTuple x)).symm.trans (congrArg v he)

namespace Conditions
variable (h : Conditions M B θ f)
include h

theorem shifted_zero : shifted B (0 : Ext M) f = f := by
  rw [shifted,Ext.zero_base,Ext.zero_label,Ext.rep_zero,h.action_zero]

theorem projective (s t : Ext M) : ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ x, shifted B s (shifted B t f) x = c * shifted B (s+t) f x := by
  let n := Ext.carry s.base t.base
  let a := Ext.rep s.base
  let b := Ext.rep t.base
  let u := Ext.rep (s+t).base
  have h1 : u + castZ n = a+b := carry_vec s.base t.base
  have h2 : (s+t).label + M *ᵥ n = s.label + t.label := sub_add_cancel _ _
  refine ⟨Gowers.e (-(B b a + dot t.label a)) * (θ n * Gowers.e (B u (castZ n))),?_,?_⟩
  · rw [norm_mul,norm_mul,phase_norm,phase_norm,h.norm_phase,one_mul,one_mul]
  · intro x
    change action B a s.label (action B b t.label f) x = _ * action B u (s+t).label f x
    rw [h.compose,← h1,← h2,h.reindex]
    simp only [mul_assoc]

theorem same_pair (s : Ext M) {g g' : Vec d → ℂ} (hg : Automorphic B θ g)
    (hg' : Automorphic B θ g') : pair (shifted B s g) (shifted B s g') = pair g g' := by
  rw [pair,pair,← integral_add_right_eq_self (μ := haar d)
    (fun x => conj (g (Ext.rep x)) * g' (Ext.rep x)) s.base]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hp := (h.periodic_pair hg hg').add x s.base
  dsimp only at hp ⊢
  rw [← hp,shifted,shifted,action,action,map_mul]
  linear_combination conj (g (Ext.rep x+Ext.rep s.base)) * g' (Ext.rep x+Ext.rep s.base) *
    unit_cancel (phase_norm (-(B (Ext.rep s.base) (Ext.rep x) + dot s.label (Ext.rep x))))

theorem pair_difference (s t : Ext M) :
    ‖pair (shifted B s f) (shifted B t f)‖^2 = weight B f (s-t) := by
  have he := h.same_pair t (h.preserves (Ext.rep (s-t).base) (s-t).label) h.shift
  change pair (shifted B t (shifted B (s-t) f)) (shifted B t f) =
    pair (shifted B (s-t) f) f at he
  rw [weight,← he]
  obtain ⟨c,hc,hp⟩ := h.projective t (s-t)
  have hmul : pair (shifted B t (shifted B (s-t) f)) (shifted B t f) =
      conj c * pair (shifted B s f) (shifted B t f) := by
    unfold pair
    simp only [hp,add_sub_cancel,map_mul,mul_assoc, integral_const_mul]
  rw [hmul,norm_mul,Complex.norm_conj,hc,one_mul]

end Conditions
#print axioms Conditions.projective
#print axioms Conditions.pair_difference
end Cyclic.Sharp.Twist
