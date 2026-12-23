import DenomPowers

/-! Common denominators on three-cubes. The coefficients are those
after projection, with integral alternating sum on the given event.
The output map and the characteristic of the finite group are unrestricted. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Denom
open Counting Cube
set_option autoImplicit false

variable {H J V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]

/-- A single denominator, with an explicit bit bound independent of K and H. -/
theorem common_denominator (E : Box H → Prop) (w : Idx → H → J → ℚ)
    (B : ℕ) (hB : 1 ≤ B)
    (hs : ∀ i x, ∃ d : ℕ, 0 < d ∧ d ≤ 2^B ∧ ∀ j, (w i x j).den ∣ d)
    (hE : 0 < pr E)
    (h : ∀ u, E u → ∀ j, ∃ z : ℤ, alt (fun i => w i (vertex i u) j) = (z : ℚ)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(B*(B*(14*B)^5)) ∧
      pr E^10/2 ≤ pr (fun u => E u ∧ ∀ j, (w base u.1 j).den ∣ D) := by
  choose d hd hb hw using hs
  let L := fun i x => symbols (d i x) (w i x)
  have hL : ∀ i x, (L i x).card ≤ B :=
    fun i x => symbols_card _ (hd i x) (hb i x)
  have hr : ∀ u, E u → ∀ n ∈ L base u.1, ∃ i : Idx, i ≠ base ∧ n ∈ L i (vertex i u) := by
    intro u hu n hn
    apply symbols_elsewhere (fun i => d i (vertex i u)) (fun i => w i (vertex i u))
      (fun i => hd i _) (fun i => hw i _) (h u hu) n
    simpa only [vertex_base] using hn
  obtain ⟨T,hT,hp⟩ := seven_position E L B hB hL hE hr
  refine ⟨common B T, common_pos B T, (common_le B T).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hT)), hp.trans ?_⟩
  exact pr_mono fun u hu => ⟨hu.1,
    common_dvd (hd base u.1) (hb base u.1) (hw base u.1) hu.2⟩

#print axioms common_denominator

/-- The density of the projection to the base is at least the cube density. -/
theorem project_count (E : Box H → Prop) (P : H → Prop)
    {R : ℝ} (h : size H^4/R ≤ num (fun u => E u ∧ P u.1)) :
    size H/R ≤ num (fun x => (∃ t : Trip H, E (x,t)) ∧ P x) := by
  let A := fun x => (∃ t : Trip H, E (x,t)) ∧ P x
  have hp : 1/R ≤ pr (fun u => E u ∧ P u.1) := by
    rw [le_pr, box_size, div_mul_eq_mul_div, one_mul]
    exact h
  have ha : 1/R ≤ pr A := by
    rw [← pr_pad A (Trip H)]
    exact hp.trans (pr_mono fun u hu => ⟨⟨u.2,hu.1⟩,hu.2⟩)
  rw [le_pr, div_mul_eq_mul_div, one_mul] at ha
  exact ha

theorem common_denominator_num (E : Box H → Prop) (w : Idx → H → J → ℚ)
    (B : ℕ) (hB : 1 ≤ B)
    (hs : ∀ i x, ∃ d : ℕ, 0 < d ∧ d ≤ 2^B ∧ ∀ j, (w i x j).den ∣ d)
    {K : ℝ} (hk : 2 ≤ K) (hE : size H^4/K ≤ num E)
    (h : ∀ u, E u → ∀ j, ∃ z : ℤ, alt (fun i => w i (vertex i u) j) = (z : ℚ)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(B*(B*(14*B)^5)) ∧
      size H^4/K^11 ≤ num (fun u => E u ∧ ∀ j, (w base u.1 j).den ∣ D) ∧
      size H/K^11 ≤ num (fun x => (∃ t : Trip H, E (x,t)) ∧ ∀ j, (w base x j).den ∣ D) := by
  obtain ⟨D,hD,hd,hp⟩ := common_denominator E w B hB hs (pr_pos hk hE) h
  have hc := retained hk hE hp
  exact ⟨D,hD,hd,hc,project_count E (fun x => ∀ j, (w base x j).den ∣ D) hc⟩

#print axioms common_denominator_num

theorem clear_coord {x : ℚ} {D : ℕ} (h : x.den ∣ D) : ∃ z : ℤ, (D:ℚ)*x = z := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨k*x.num, ?_⟩
  rw [Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast, mul_comm]

theorem coord_bound {x : ℚ} {D M L : ℕ} {z : ℤ}
    (hd : D ≤ 2^L) (hx : |x| ≤ 2^M) (hz : (D:ℚ)*x = z) :
    z.natAbs ≤ 2^(L+M) := by
  have he : |(z:ℚ)| ≤ 2^(L+M) := by
    rw [← hz, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_add]
    exact mul_le_mul (by exact_mod_cast hd) hx (abs_nonneg _) (by positivity)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at he
  exact_mod_cast he

theorem clear_vector {v : J → ℚ} {D M L : ℕ}
    (hd : D ≤ 2^L) (hv : ∀ j, |v j| ≤ 2^M) (h : ∀ j, (v j).den ∣ D) :
    ∃ z : J → ℤ, (∀ j, (z j).natAbs ≤ 2^(L+M)) ∧ (D:ℚ) • v = fun j => (z j : ℚ) := by
  choose z hz using fun j => clear_coord (h j)
  exact ⟨z, fun j => coord_bound hd (hv j) (hz j), funext hz⟩

/-- The common list is the output linear map divided by D. No bound
is imposed on the height of its columns. -/
theorem common_integral_box (E : Box H → Prop) (w : Idx → H → J → ℚ)
    (U : (J → ℚ) →ₗ[ℚ] V) (B M : ℕ) (hB : 1 ≤ B)
    (hs : ∀ i x, ∃ d : ℕ, 0 < d ∧ d ≤ 2^B ∧ ∀ j, (w i x j).den ∣ d)
    (hm : ∀ u, E u → ∀ j, |w base u.1 j| ≤ 2^M)
    {K : ℝ} (hk : 2 ≤ K) (hE : size H^4/K ≤ num E)
    (h : ∀ u, E u → ∀ j, ∃ z : ℤ, alt (fun i => w i (vertex i u) j) = (z : ℚ)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(B*(B*(14*B)^5)) ∧
      size H/K^11 ≤ num (fun x => (∃ t : Trip H, E (x,t)) ∧
        ∃ z : J → ℤ, (∀ j, (z j).natAbs ≤ 2^(B*(B*(14*B)^5)+M)) ∧
          U (w base x) = ((D:ℚ)⁻¹ • U) (fun j => (z j : ℚ))) := by
  obtain ⟨D,hD,hd,_,hp⟩ := common_denominator_num E w B hB hs hk hE h
  refine ⟨D,hD,hd,hp.trans (num_mono ?_)⟩
  rintro x ⟨⟨t,ht⟩,hdiv⟩
  obtain ⟨z,hz,he⟩ := clear_vector hd (hm (x,t) ht) hdiv
  refine ⟨⟨t,ht⟩,z,hz,?_⟩
  rw [← he, LinearMap.smul_apply, map_smul, inv_smul_smul₀ (by positivity : (D:ℚ) ≠ 0)]

#print axioms common_integral_box
end Cyclic.Denom
end
