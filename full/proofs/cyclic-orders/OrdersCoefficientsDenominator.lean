import OrdersCoefficientsTorsion
import DenomExactBox
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Clear a vector of rational coefficients simultaneously at every order.
The local denominator may vary arbitrarily with the input. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V W : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [AddCommGroup W]
variable {k d b n : ℕ}

lemma alt_map (L : V →+ W) (f : Word k → V) :
    L (alt f) = alt (fun w => L (f w)) := by
  simp only [alt,map_sum,map_zsmul]

def residue (d : ℕ) : (Fin d → ℚ) →+ (Fin d → ℚ ⧸ AddSubgroup.zmultiples (1:ℚ)) :=
  AddMonoidHom.mk' (fun v i => QuotientAddGroup.mk' _ (v i))
    (by intro v w; funext i; simp only [Pi.add_apply,map_add])

lemma residue_zero {v : Fin d → ℚ} : residue d v = 0 ↔ ∀ i, ∃ z : ℤ, v i = z := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  change QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℚ)) (v i) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul,mul_one,eq_comm]

lemma residue_scaled {v : Fin d → ℚ} {D : ℕ} (hD : 0 < D) :
    D • residue d v = 0 ↔ ∀ i, (v i).den ∣ D := by
  rw [← map_nsmul,residue_zero]
  simp only [Pi.smul_apply,nsmul_eq_mul]
  exact forall_congr' fun _ => ⟨fun ⟨_,h⟩ => den_dvd_of_scaled hD h,clear_coord⟩

theorem common_denominator (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n b d : ℕ} {H : Type} [AddCommGroup H] [Fintype H]
      (A : H → Prop) (v : H → Fin d → ℚ),
      (∀ x, A x → ∃ m : ℕ, 0 < m ∧ m ≤ 2^b ∧ ∀ i, (v x i).den ∣ m) →
      eps n ≤ Cube.pr (fun x : Params (k+1) H => inside A x ∧
        ∀ i, ∃ z : ℤ, alt (fun w => v (slot w x)) i = z) →
      ∃ (S : H → Prop) (D : ℕ), (∀ x, S x → A x) ∧ eps (C*n) ≤ Cube.pr S ∧
        0 < D ∧ D ≤ 2^(exponentBits k*b) ∧ ∀ x, S x → ∀ i, (v x i).den ∣ D := by
  obtain ⟨C,hC,h⟩ := common_exponent k
  refine ⟨C,hC,?_⟩
  intro n b d H _ _ A v hv hc
  have hq (x) (hx : A x) : ∃ m : ℕ, 0 < m ∧ m ≤ 2^b ∧ m • residue d (v x) = 0 := by
    obtain ⟨m,hm,hb,hv⟩ := hv x hx
    exact ⟨m,hm,hb,(residue_scaled hm).mpr hv⟩
  have he : eps n ≤ Cube.pr (exactCube (d := k+1) A (fun x => residue d (v x))) := by
    apply hc.trans
    apply Cube.pr_mono
    intro x hx
    refine ⟨hx.1,?_⟩
    rw [← alt_map (residue d) (fun w => v (slot w x))]
    exact residue_zero.mpr hx.2
  obtain ⟨S,D,hs,hpr,hD,hb,hd⟩ := h A _ hq he
  exact ⟨S,D,hs,hpr,hD,hb,fun x hx => (residue_scaled hD).mp (hd x hx)⟩

#print axioms common_denominator
end Cyclic.Orders.Coefficients
end
