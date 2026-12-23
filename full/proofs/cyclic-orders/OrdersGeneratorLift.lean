import OrdersGeneratorKernel

noncomputable section
namespace Cyclic.Orders.Joint.Short
open Finset Function
open NearFour.Exact
open NearFour.Exact.DenomGrid (select_values toggle bits_lcm)
open NearFour.Anchor (Free read read_apply input relation)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open NearFour.Anchor (realZ realZ_bound Z)
variable {G : Type} [AddCommGroup G] {m K : ℕ} {u : Fin m → G}

def Legal (u : Fin m → G) (K : ℕ) (x : G) (v : Vec m) :=
  ‖v‖ ≤ K ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ K ∧ ∃ z : Z m, d • x = read u z ∧ d • v = realZ z

lemma legal_of_frame {S : Set G} (h : Frame K S u) {x : G} (hx : x ∈ sums K S) :
    ∃ v, Legal u K x v := by
  obtain ⟨d,hd,hm,z,hz,he⟩ := h.get _ hx
  have hr : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hr' : (d:ℝ) ≠ 0 := by linarith
  refine ⟨(d:ℝ)⁻¹ • realZ z,?_,d,hd,hm,z,he,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)).trans
      (realZ_bound hz)
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hr']

lemma Legal.scale {x : G} {v : Vec m} (h : Legal u K x v) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ K ∧ ∀ D : ℕ, d ∣ D →
      ∃ z : Z m, D • x = read u z ∧ D • v = realZ z := by
  obtain ⟨d,hd,hk,z,hx,hz⟩ := h.2
  refine ⟨d,hd,hk,?_⟩
  rintro D ⟨t,rfl⟩
  exact ⟨t • z,by rw [map_nsmul,mul_comm,mul_smul,hx],
    by rw [map_nsmul,mul_comm,mul_smul,hz]⟩

lemma short_relation {D : ℕ} {v : Vec m} {z : Z m}
    (hd : 1 ≤ D) (hD : D ≤ K^3) (hv : ‖v‖ ≤ 3*(K:ℝ))
    (he : read u z = 0) (hz : D • v = realZ z) :
    v ∈ space u (3*K^4) := by
  have h₁ : ‖realZ z‖ ≤ ((3*K^4:ℕ):ℝ) := by
    rw [←hz]
    refine (norm_nsmul_le ..).trans ((mul_le_mul (Nat.cast_le.mpr hD) hv
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    push_cast
    ring
  have h₂ (i) : (z i).natAbs ≤ 3*K^4 := by
    have h := (norm_le_pi_norm _ i).trans h₁
    change ‖(z i:ℝ)‖ ≤ _ at h
    rw [Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at h
    exact Nat.cast_le.mp h
  apply ((space u (3*K^4)).smul_mem_iff
    (Nat.cast_ne_zero.mpr (by omega : D ≠ 0) : (D:ℝ) ≠ 0)).mp
  rw [Nat.cast_smul_eq_nsmul,hz]
  exact Submodule.subset_span
    (show realZ z ∈ relations u (3*K^4) from ⟨z,he,h₂,rfl⟩)

lemma additive {x y : G} {w : G → Vec m}
    (hx : Legal u K x (w x)) (hy : Legal u K y (w y)) (hz : Legal u K (x+y) (w (x+y))) :
    cls u (3*K^4) w (x+y) = cls u (3*K^4) w x + cls u (3*K^4) w y := by
  obtain ⟨a,ha,ha',A⟩ := hx.scale
  obtain ⟨b,hb,hb',B⟩ := hy.scale
  obtain ⟨c,hc,hc',C⟩ := hz.scale
  let D := a*b*c
  have hD : D ≤ K^3 := by rw [pow_succ,sq];exact Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hc'
  have h₀ : 1 ≤ D := Nat.mul_pos (Nat.mul_pos ha hb) hc
  obtain ⟨r,hr,er⟩ := A D (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  obtain ⟨s,hs,es⟩ := B D (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  obtain ⟨t,ht,et⟩ := C D (dvd_mul_left ..)
  have hrel : w (x+y) - (w x + w y) ∈ space u (3*K^4) := by
    apply short_relation (z:=t-(r+s)) h₀ hD
    · refine (norm_sub_le _ _).trans ((add_le_add hz.1 ((norm_add_le _ _).trans
        (add_le_add hx.1 hy.1))).trans_eq ?_)
      ring
    · rw [map_sub,map_add,← ht,← hr,← hs,smul_add,sub_self]
    rw [map_sub,map_add,smul_sub,smul_add,er,es,et]
  rw [cls,cls,cls,←map_add,←sub_eq_zero,←map_sub,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  refine ⟨0,?_,?_⟩
  · change read u 0 = x+y-(x+y)
    rw [map_zero,sub_self]
  change w (x+y)-(w x+w y)-realZ 0 ∈ _
  rw [map_zero,sub_zero]
  exact hrel

#print axioms additive
end Cyclic.Orders.Joint.Short
end
