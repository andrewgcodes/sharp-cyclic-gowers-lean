import OrdersNearFourIntervalDefs

/-! Linear substitution after multiplying by the actual signed integers.
The same word is read in the real and the residue coordinates. Only
the real channel divides out the common scalar. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope
open Finset
open scoped Classical
set_option autoImplicit false
variable {r m s d : ℕ}

namespace WordRead
variable (B : Vec s →ₗ[ℝ] Vec m) (c : Fin m → Y r) (L : Vec d →ₗ[ℝ] Fin m → Y r)

def expression (z : Vec d) (y : Vec s) : Y r := ∑ i, B y i • (c i + L z i)

def row (v : Y r →ₗ[ℝ] ℝ) : (Fin m → Y r) →ₗ[ℝ] Vec s →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a y => ∑ i, B y i * v (a i))
    (by intros; simp only [Pi.add_apply,map_add,mul_add,sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,map_smul,smul_eq_mul,mul_sum];exact sum_congr rfl fun _ _ =>
      mul_left_comm _ _ _)
    (by intros; simp only [map_add,Pi.add_apply,add_mul,sum_add_distrib])
    (by intros; simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc])

def form (v : Y r →ₗ[ℝ] ℝ) : BiAffine d s where
  const := 0
  left := 0
  right := row B v c
  bil := (row B v).comp L

lemma form_eval (v : Y r →ₗ[ℝ] ℝ) (z : Vec d) (y : Vec s) :
    (form B c L v).eval z y = v (expression B c L z y) := by
  simp only [form,BiAffine.eval,row,LinearMap.comp_apply,LinearMap.mk₂_apply,LinearMap.zero_apply,
    zero_add,expression,map_sum,map_smul,map_add,smul_eq_mul,mul_add,sum_add_distrib]

def main (D : ℝ) : BiAffine d s := form B c L (D⁻¹ • LinearMap.fst ℝ ℝ (Vec r))

def residue (j : Fin r) : BiAffine d s :=
  form B c L (-((LinearMap.proj j).comp (LinearMap.snd ℝ ℝ (Vec r))))

def coefficients (U : Vec r) (D : ℝ) : Vec r := fun j => D⁻¹ * U j

lemma main_eval (D : ℝ) (z : Vec d) (y : Vec s) :
    (main B c L D).eval z y = D⁻¹ * (expression B c L z y).1 :=
  form_eval B c L _ _ _

lemma residue_eval (j : Fin r) (z : Vec d) (y : Vec s) :
    (residue B c L j).eval z y = -(expression B c L z y).2 j :=
  form_eval B c L _ _ _

lemma coefficients_eval (U : Vec r) (D : ℝ) (e : Vec r) :
    ∑ j, coefficients U D j * e j = D⁻¹ * read U e := by
  simp only [coefficients,read,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc,mul_sum]

lemma integer_eval (z : Vec d) (y : Vec s) {l : Fin m → ℤ}
    (hl : ∀ i, (l i : ℝ) = B y i) :
    expression B c L z y = ∑ i, l i • (c i + L z i) := by
  refine sum_congr rfl fun i _ => ?_
  rw [← hl,Int.cast_smul_eq_zsmul]

end WordRead

theorem Small.represent {U : Vec r} {W : Submodule ℝ (Vec r)}
    {C R : ℝ} {x : Y r} (hx : Small U W C x) (hg : Gap U W R) :
    ∃ e : Vec r, ‖e‖ ≤ C+r*R ∧ read U e = x.1 ∧ Coord.integral (e - x.2) := by
  obtain ⟨z,hz,he,w,hw,hi⟩ := hx
  obtain ⟨a,ha,hb⟩ := hg.cover w hw
  refine ⟨z + (w-a),(norm_add_le _ _).trans (add_le_add hz hb),?_,?_⟩
  · rw [map_add,map_sub,hg.zero w hw,ha.1,sub_zero,add_zero,he]
  rw [show z + (w-a)-x.2 = (z+w-x.2)-a by abel]
  exact hi.sub ha.2

namespace WordRead
variable (B : Vec s →ₗ[ℝ] Vec m) (c : Fin m → Y r) (L : Vec d →ₗ[ℝ] Fin m → Y r)

theorem finish {U : Vec r} {W : Submodule ℝ (Vec r)} {C R D f M : ℝ} (z : Vec d) (y : Vec s)
    (hg : Gap U W R) (hd : D ≠ 0) (hb : C+r*R ≤ M)
    (h : Small U W C ((D*f,0) - expression B c L z y)) :
    ∃ e : Vec r, (∀ j, |e j| ≤ M) ∧
      (∀ j, ∃ a : ℤ, e j - (residue B c L j).eval z y = a) ∧
      f = (main B c L D).eval z y + ∑ j, coefficients U D j * e j := by
  obtain ⟨e,he,hr,hi⟩ := h.represent hg
  refine ⟨e,fun j => (show |e j| ≤ ‖e‖ from norm_le_pi_norm e j).trans (he.trans hb),?_,?_⟩
  · intro j
    rw [residue_eval]
    simpa only [Prod.snd_sub,zero_sub,Pi.sub_apply,Pi.neg_apply] using hi j
  rw [coefficients_eval,main_eval,hr,Prod.fst_sub,← mul_add,add_sub_cancel,inv_mul_cancel_left₀ hd]

#print axioms finish
end WordRead
end Cyclic.Orders.NearFour.Slope
end
