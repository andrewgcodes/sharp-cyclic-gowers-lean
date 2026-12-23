import OrdersLayersExactFourDefs

/-! Precompose the cubic with arbitrary linear coordinates before
coefficient reduction. No bound on these linear maps is used. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]

def substitute (T : Form V) (a b c : E →ₗ[ℝ] V) : Form E :=
  LinearMap.mk₂ ℝ (fun x y => (T (a x) (b y)).comp c)
    (by intro x x' y; apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply,
      map_add,LinearMap.add_apply])
    (by intro r x y; apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply,
      map_smul,LinearMap.smul_apply])
    (by intro x y y'; apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply,
      map_add,LinearMap.add_apply])
    (by intro r x y; apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply,
      map_smul,LinearMap.smul_apply])

def form (T : Form V) (p z : E →ₗ[ℝ] V) : Form E :=
  (1/2:ℝ) • substitute T p z z + (-1/2:ℝ) • substitute T p p z +
    (1/6:ℝ) • substitute T p p p

theorem form_diag (T : Form V) (p z : E →ₗ[ℝ] V) (x : E) :
    form T p z x x x = phase T (z x,p x) := by
  simp only [phase,eval,form,LinearMap.add_apply,LinearMap.smul_apply,
    substitute,LinearMap.mk₂_apply,LinearMap.comp_apply,smul_eq_mul]
  ring

def pull (T : Form V) (R : E →ₗ[ℝ] V × V) : Form E :=
  form T ((LinearMap.snd ℝ V V).comp R) ((LinearMap.fst ℝ V V).comp R)

theorem pull_diag (T : Form V) (R : E →ₗ[ℝ] V × V) (x : E) :
    pull T R x x x = phase T (R x) := form_diag T _ _ x

#print axioms form_diag
#print axioms pull_diag
end Cyclic.Orders.NearFour.Exact.Cubic
end
