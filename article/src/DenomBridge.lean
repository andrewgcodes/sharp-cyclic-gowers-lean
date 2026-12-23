import Denom
import ShortProjection

/-! Clearing the relation rows and applying the integer projection from
Cyclic.Short. A local denominator is required per point, not per event. -/

noncomputable section
open Finset Matrix
open scoped Classical
namespace Cyclic.Denom
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
variable {d B M B' M' : ℕ}

def Coords (B M : ℕ) (v : Fin d → ℚ) : Prop :=
  (∃ D : ℕ, 0 < D ∧ D ≤ 2^B ∧ ∀ j, (v j).den ∣ D) ∧ ∀ j, |v j| ≤ 2^M

theorem den_dvd_of_scaled {D : ℕ} (hd : 0 < D) {x : ℚ} {z : ℤ} (h : (D:ℚ)*x = z) :
    x.den ∣ D := by
  have he : x = (z : ℚ) / (D : ℚ) := by
    rw [eq_div_iff (by positivity : (D:ℚ) ≠ 0), mul_comm]
    exact h
  have hv := Rat.den_dvd z D
  rw [Rat.divInt_eq_div, Int.cast_natCast, ← he] at hv
  exact Int.natCast_dvd_natCast.mp hv

theorem abs_cast_bound {z : ℤ} (hz : z.natAbs ≤ 2^M) : |(z:ℚ)| ≤ 2^M := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hz

theorem Coords.of_scaled {v : Fin d → ℚ} {D : ℕ} {z : Fin d → ℤ}
    (hd : 0 < D) (hb : D ≤ 2^B) (hz : ∀ j, (z j).natAbs ≤ 2^M)
    (he : (D:ℚ) • v = Short.rat z) : Coords B M v := by
  have ha (j) : (D:ℚ)*v j = ↑(z j) := congrFun he j
  refine ⟨⟨D,hd,hb,fun j => den_dvd_of_scaled hd (ha j)⟩,fun j => ?_⟩
  calc
    _ ≤ |(D:ℚ)| * |v j| := le_mul_of_one_le_left (abs_nonneg _) (by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (show 1 ≤ D from hd))
    _ ≤ _ := by rw [← abs_mul, ha]; exact abs_cast_bound (hz j)

theorem Coords.int {z : Fin d → ℤ} (hz : ∀ j, (z j).natAbs ≤ 2^B) :
    Coords B B (Short.rat z) :=
  ⟨⟨1,by decide,one_le_pow₀ (by decide),by simp [Short.rat]⟩,
    fun j => abs_cast_bound (hz j)⟩

theorem Coords.zero (d B : ℕ) : Coords B B (0 : Fin d → ℚ) := by
  refine ⟨⟨1,by decide,one_le_pow₀ (by decide),?_⟩,?_⟩ <;> simp

theorem Coords.sub {v w : Fin d → ℚ} (hv : Coords B M v) (hw : Coords B' M' w) :
    Coords (B+B') (M+M'+1) (v-w) := by
  obtain ⟨⟨D,hd,hD,hv⟩,hv'⟩ := hv
  obtain ⟨⟨D',hd',hD',hw⟩,hw'⟩ := hw
  refine ⟨⟨D*D',by positivity,by rw [pow_add]; exact Nat.mul_le_mul hD hD',?_⟩,?_⟩
  · intro j
    exact (Rat.sub_den_dvd (v j) (w j)).trans (mul_dvd_mul (hv j) (hw j))
  · intro j
    have h₁ : |v j| ≤ (2:ℚ)^(M+M') :=
      (hv' j).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
    have h₂ : |w j| ≤ (2:ℚ)^(M+M') :=
      (hw' j).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
    rw [Pi.sub_apply,pow_succ]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem Coords.alternation {v : Idx → Fin d → ℚ} (hv : ∀ i, Coords B B (v i)) :
    Coords (8*B) (8*B+7) (alt v) := by
  have hs (i j k l : Idx) := ((hv i).sub (hv j)).sub ((hv k).sub (hv l))
  have h := (hs (false,false,false) (false,false,true) (false,true,false) (false,true,true)).sub
    (hs (true,false,false) (true,false,true) (true,true,false) (true,true,true))
  unfold alt
  convert h using 1 <;> ring

theorem map_alt (U : (Fin d → ℚ) →ₗ[ℚ] V) (v : Idx → Fin d → ℚ) :
    U (alt v) = alt (fun i => U (v i)) := by simp only [alt,map_sub]

/-- Bit limit for a row of the relation matrix after clearing its
denominator, independent of the number of cubes. -/
def rowBits (B : ℕ) := 9*B + (9*B+8)

theorem clear_relation (v : Idx → Fin d → ℚ) (hv : ∀ i, Coords B B (v i))
    (c : Fin d → ℤ) (hc : ∀ j, (c j).natAbs ≤ 2^B) :
    ∃ a : Fin d → ℤ, (∀ j, (a j).natAbs ≤ 2^(rowBits B)) ∧
      ∃ t : ℚ, t ≠ 0 ∧ Short.rat a = t • (alt v - Short.rat c) := by
  have hr : Coords (9*B) (9*B+8) (alt v - Short.rat c) := by
    convert (Coords.alternation hv).sub (Coords.int hc) using 1 <;> ring
  obtain ⟨⟨D,hD,hd,hdiv⟩,ha⟩ := hr
  obtain ⟨a,ha,he⟩ := clear_vector hd ha hdiv
  exact ⟨a,ha,D,by positivity,he.symm⟩

#print axioms clear_relation

def projectedBits (B : ℕ) := B + ((rowBits B)^5 + (B+B))

def act (P : Matrix (Fin d) (Fin d) ℤ) : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
  (P.map (fun z => (z : ℚ))).mulVecLin

theorem act_rat (P : Matrix (Fin d) (Fin d) ℤ) (z : Fin d → ℤ) :
    act P (Short.rat z) = Short.rat (P *ᵥ z) := by
  ext j
  simp [act, Short.rat, Matrix.mulVec_apply, dotProduct]

variable {ι : Type} {A : ι → Fin d → ℤ}

theorem project_coords (p : Short.Pivot A (2^(rowBits B))) (hd : d ≤ B)
    {v : Fin d → ℚ} (hv : Coords B B v) :
    Coords B (projectedBits B) (act p.proj v) := by
  obtain ⟨⟨D,hD,hD',hdiv⟩,ha⟩ := hv
  obtain ⟨z,hz,he⟩ := clear_vector hD' ha hdiv
  have he' : (D:ℚ) • act p.proj v = Short.rat (p.proj *ᵥ z) := by
    rw [← map_smul, he, ← act_rat]
    rfl
  apply Coords.of_scaled hD hD' _ he'
  intro j
  apply (p.proj_vec_le z hz j).trans
  rw [projectedBits, pow_add 2 B ((rowBits B)^5 + (B+B)), pow_add 2 ((rowBits B)^5)]
  refine Nat.mul_le_mul (hd.trans Nat.lt_two_pow_self.le)
    (Nat.mul_le_mul_right _ (Short.bound_le ?_ ?_ le_rfl))
  · unfold rowBits
    omega
  · unfold rowBits
    omega

/-- One integer projection works simultaneously for any family of rows
and factors the output map. No independence of the output columns is needed. -/
theorem project_alternations (U : (Fin d → ℚ) →ₗ[ℚ] V)
    (hd : d ≤ B) (v : ι → Idx → Fin d → ℚ) (hv : ∀ u i, Coords B B (v u i))
    (h : ∀ u, ∃ c : Fin d → ℤ, (∀ j, (c j).natAbs ≤ 2^B) ∧
      alt (fun i => U (v u i)) = U (Short.rat c)) :
    ∃ (P : Matrix (Fin d) (Fin d) ℤ) (U' : (Fin d → ℚ) →ₗ[ℚ] V),
      U = U'.comp (act P) ∧
      (∀ x, Coords B B x → Coords B (projectedBits B) (act P x)) ∧
      ∀ u j, ∃ z : ℤ, alt (fun i => act P (v u i) j) = (z : ℚ) := by
  choose c hc he using h
  choose A ha ht using fun u => clear_relation (v u) (hv u) (c u) (hc u)
  obtain ⟨p⟩ := Short.exists_pivot A ha
  have hk (u) : U (Short.rat (A u)) = 0 := by
    obtain ⟨t,_,ht⟩ := ht u
    rw [ht,map_smul,map_sub,map_alt,he,sub_self,smul_zero]
  obtain ⟨U',hu⟩ := p.factor U hk
  refine ⟨p.proj,U',hu,fun _ => project_coords p hd,?_⟩
  intro u j
  have hz : act p.proj (Short.rat (A u)) = 0 := by
    rw [act_rat,p.proj_kills]
    ext
    simp [Short.rat]
  obtain ⟨t,hne,ht⟩ := ht u
  rw [ht,map_smul,smul_eq_zero,or_iff_right hne,map_sub,sub_eq_zero,map_alt,act_rat] at hz
  exact ⟨(p.proj *ᵥ c u) j, congrFun hz j⟩

#print axioms project_coords
#print axioms project_alternations

end Cyclic.Denom
end
