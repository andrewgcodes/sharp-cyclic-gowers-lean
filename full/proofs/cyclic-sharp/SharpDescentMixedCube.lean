import SharpDescentMixedDefs
import SharpShortCharacters
import GowersOrthogonality

/-! Exact integer labels from averaged U³ powers. A phase independent
of the torus variable leaves a bounded weight on each surviving cube. -/
noncomputable section
namespace Cyclic.Sharp.Mixed
open MeasureTheory UnitAddTorus Finset
open scoped BigOperators Classical ComplexConjugate
set_option autoImplicit false

variable {H : Type} [AddCommGroup H] {t : ℕ}

def gate (P : Prop) (k : Z t) (z : Torus t) := if P then conj (mFourier k z) else 0

lemma gate_sub (P Q : Prop) (k l : Z t) (z : Torus t) :
    gate P k z * conj (gate Q l z) = gate (P ∧ Q) (k-l) z := by
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp [gate,hP,hQ,sub_eq_add_neg,mFourier_add,mFourier_neg]

def corner (f : H → ℂ) (u : Cube.Box H) : ℂ :=
  Gowers.cube (fun _ => f) (Fin.cons u.2.1 (Fin.cons u.2.2.1
    (Fin.cons u.2.2.2 (fun _ : Fin 0 => 0)))) u.1

lemma corner_bound {ψ : H → ℂ} (hψ : ∀ x, ‖ψ x‖ ≤ 1) (u : Cube.Box H) :
    ‖corner ψ u‖ ≤ 1 := by
  rw [corner,Gowers.cube,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => by rw [Gowers.norm_twist]; exact hψ _)

lemma corner_mul (f g : H → ℂ) (u : Cube.Box H) :
    corner (fun x => f x * g x) u = corner f u * corner g u := by
  simp only [corner,Gowers.cube,Gowers.twist_mul,prod_mul_distrib]

lemma gate_corner (E : H → Prop) (γ : H → Z t) (u : Cube.Box H) (z : Torus t) :
    corner (fun x => gate (E x) (γ x) z) u =
      gate (Cube.internal E u) (Cube.delta γ u) z := by
  rcases u with ⟨x,a,b,c⟩
  simp only [corner,Gowers.cube_cons,Gowers.cube_zero,gate_sub]
  have hv : Cube.internal E (x,a,b,c) =
      (((E x ∧ E (x+c)) ∧ (E (x+b) ∧ E (x+b+c))) ∧
        ((E (x+a) ∧ E (x+a+c)) ∧ (E (x+a+b) ∧ E (x+a+b+c)))) := by
    apply propext
    rw [Cube.vtx,Cube.inCube]
    tauto
  rw [hv]
  simp only [Cube.delta,Cube.alt,Cube.vertex,Cube.shift,Cube.addAt,Bool.false_eq_true,
    if_true,if_false,zero_add,add_zero,add_assoc]

lemma power_three [Fintype H] (f : H → ℂ) :
    Gowers.U 3 f ^ 8 = 𝔼 u : Cube.Box H, (corner f u).re := by
  suffices he : (↑(Gowers.U 3 f ^ 8) : ℂ) = 𝔼 u : Cube.Box H, corner f u by
    simpa only [Complex.ofReal_re,Complex.re_expect] using congrArg Complex.re he
  rw [show (8:ℕ) = 2^3 by decide,Gowers.U_pow (by decide),Gowers.mixed,
    expect_comm,Gowers.expect_prod]
  refine expect_congr rfl fun x _ => ?_
  rw [Gowers.expect_cons (d := 2),Gowers.expect_prod]
  refine expect_congr rfl fun a _ => ?_
  rw [Gowers.expect_cons (d := 1),Gowers.expect_prod]
  refine expect_congr rfl fun b _ => ?_
  rw [Gowers.expect_cons (d := 0)]
  refine expect_congr rfl fun c _ => ?_
  have he (h : Fin 0 → H) : h = (fun _ => 0) := Subsingleton.elim _ _
  simp only [he,Fintype.expect_const,corner]

def summand (E : H → Prop) (γ : H → Z t) (ψ : H → ℂ) (u : Cube.Box H) (z : Torus t) :=
  corner ψ u * gate (Cube.internal E u) (Cube.delta γ u) z

lemma summand_continuous (E : H → Prop) (γ : H → Z t) (ψ : H → ℂ) (u : Cube.Box H) :
    Continuous (summand E γ ψ u) := by
  unfold summand gate
  split
  · exact continuous_const.mul (Complex.continuous_conj.comp (mFourier _).continuous)
  · exact continuous_const

lemma summand_bound (E : H → Prop) (γ : H → Z t) {ψ : H → ℂ}
    (hψ : ∀ x, ‖ψ x‖ ≤ 1) (u : Cube.Box H) :
    (∫ z, (summand E γ ψ u z).re ∂haar t) ≤ if Cube.valid E γ u then (1:ℝ) else 0 := by
  have hi := (summand_continuous E γ ψ u).integrable_of_hasCompactSupport
    (μ := haar t) (HasCompactSupport.of_compactSpace _)
  refine (integral_re hi).le.trans ?_
  rcases u with ⟨x,a,b,c⟩
  simp only [summand,gate,Cube.valid,← Cube.delta_zero]
  by_cases h : Cube.internal E (x,a,b,c)
  · simp only [h,if_true,true_and,integral_const_mul,integral_conj,torus_integral_char]
    split
    · simp only [map_one,mul_one]
      exact (Complex.re_le_norm _).trans (corner_bound hψ _)
    · simp
  · simp [h]

#print axioms power_three
#print axioms summand_bound

end Cyclic.Sharp.Mixed
