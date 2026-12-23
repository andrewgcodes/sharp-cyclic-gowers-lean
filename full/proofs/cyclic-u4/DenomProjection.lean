import DenomBridge

/-! Section 8.1, from rational label descriptions and an integral
description of their alternating sum to a single integral box. -/

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Denom
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
variable {d B : ℕ}

def RationalBox (B : ℕ) (U : (Fin d → ℚ) →ₗ[ℚ] V) (v : V) : Prop :=
  ∃ (D : ℕ) (z : Fin d → ℤ), 0 < D ∧ D ≤ 2^B ∧ (∀ j, (z j).natAbs ≤ 2^B) ∧
    D • v = U (Short.rat z)

def IntegralBox (B : ℕ) (U : (Fin d → ℚ) →ₗ[ℚ] V) (v : V) : Prop :=
  ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^B) ∧ v = U (Short.rat z)

theorem RationalBox.coords {U : (Fin d → ℚ) →ₗ[ℚ] V} {v : V}
    (hv : RationalBox B U v) : ∃ w, Coords B B w ∧ v = U w := by
  obtain ⟨D,z,hD,hd,hz,he⟩ := hv
  have hn : (D:ℚ) ≠ 0 := by positivity
  refine ⟨(D:ℚ)⁻¹ • Short.rat z, Coords.of_scaled hD hd hz (smul_inv_smul₀ hn _),?_⟩
  rw [map_smul, ← he, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]

omit [Fintype H] in
theorem choose_coords (E : Box H → Prop) (q : Idx → H → V) (U : (Fin d → ℚ) →ₗ[ℚ] V)
    (h : ∀ u, E u → ∀ i, RationalBox B U (q i (vertex i u))) :
    ∃ w : Idx → H → Fin d → ℚ, (∀ i x, Coords B B (w i x)) ∧
      ∀ u, E u → ∀ i, q i (vertex i u) = U (w i (vertex i u)) := by
  have hc (i x) : ∃ v, Coords B B v ∧ (RationalBox B U (q i x) → q i x = U v) := by
    by_cases hv : RationalBox B U (q i x)
    · obtain ⟨v,hv,he⟩ := hv.coords
      exact ⟨v,hv,fun _ => he⟩
    · exact ⟨0, Coords.zero d B, fun h => (hv h).elim⟩
  choose w hw he using hc
  exact ⟨w,hw,fun u hu i => he i _ (h u hu i)⟩

def boxBits (B : ℕ) := B*(B*(14*B)^5) + projectedBits B

/-- The list length stays d. The local descriptions need be given only
on vertices used by E, and no bound depends on the output heights. -/
theorem common_label_box (E : Box H → Prop) (q : Idx → H → V)
    (U : (Fin d → ℚ) →ₗ[ℚ] V) (B : ℕ) (hB : 1 ≤ B) (hd : d ≤ B)
    (hbox : ∀ u, E u → ∀ i, RationalBox B U (q i (vertex i u)))
    {K : ℝ} (hk : 2 ≤ K) (hE : size H^4/K ≤ num E)
    (halt : ∀ u, E u → IntegralBox B U (alt (fun i => q i (vertex i u)))) :
    ∃ W : (Fin d → ℚ) →ₗ[ℚ] V, size H/K^11 ≤ num (fun x =>
      (∃ t : Trip H, E (x,t)) ∧ IntegralBox (boxBits B) W (q base x)) := by
  obtain ⟨w,hw,hq⟩ := choose_coords E q U hbox
  let v := fun (u : {u // E u}) i => w i (vertex i u.val)
  have hv (u : {u // E u}) :
      ∃ c : Fin d → ℤ, (∀ j, (c j).natAbs ≤ 2^B) ∧
        alt (fun i => U (v u i)) = U (Short.rat c) := by
    obtain ⟨c,hc,he⟩ := halt u u.property
    refine ⟨c,hc,?_⟩
    simp only [v, ← hq u.val u.property]
    exact he
  obtain ⟨P,U',he,hP,ha⟩ := project_alternations U hd v (fun _ i => hw i _) hv
  let w' := fun i x => act P (w i x)
  have hs : ∀ i x, ∃ D : ℕ, 0 < D ∧ D ≤ 2^B ∧ ∀ j, (w' i x j).den ∣ D :=
    fun i x => (hP _ (hw i x)).1
  have hm : ∀ u, E u → ∀ j, |w' base u.1 j| ≤ 2^(projectedBits B) :=
    fun u _ => (hP _ (hw base u.1)).2
  obtain ⟨D,_,_,ht⟩ := common_integral_box E w' U' B (projectedBits B) hB hs hm hk hE
    (fun u hu => ha ⟨u,hu⟩)
  refine ⟨(D:ℚ)⁻¹ • U',ht.trans (num_mono ?_)⟩
  rintro x ⟨⟨t,hu⟩,z,hz,hout⟩
  refine ⟨⟨t,hu⟩,z,hz,?_⟩
  have hb := hq (x,t) hu base
  rw [vertex_base, he] at hb
  exact hb.trans hout

#print axioms common_label_box

theorem boxBits_le (hB : 2 ≤ B) : boxBits B ≤ B^33 := by
  have hpos : 0 < B := by omega
  have h₁ : rowBits B ≤ B^6 := by
    calc
      _ ≤ 32 * B := by unfold rowBits; omega
      _ ≤ B^5 * B := Nat.mul_le_mul_right _ ((show 32 = 2^5 by decide).le.trans
        (Nat.pow_le_pow_left hB 5))
      _ = B^6 := (pow_succ B 5).symm
  have h₂ : 14*B ≤ B^5 := by
    calc
      _ ≤ B^4 * B := Nat.mul_le_mul_right _ ((show 14 ≤ 2^4 by decide).trans
        (Nat.pow_le_pow_left hB 4))
      _ = B^5 := (pow_succ B 4).symm
  have h₃ : B * (B * (14*B)^5) ≤ B^30 := by
    calc
      _ ≤ B * (B * (B^5)^5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left h₂ 5))
      _ = B^27 := by ring
      _ ≤ B^30 := Nat.pow_le_pow_right hpos (by decide)
  have h₄ : rowBits B ^ 5 ≤ B^30 := by
    apply (Nat.pow_le_pow_left h₁ 5).trans_eq
    rw [← pow_mul]
  have h₅ : B ≤ B^30 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hpos (show 1 ≤ 30 by decide)
  calc
    _ ≤ B^30 * 8 := by unfold boxBits projectedBits; omega
    _ ≤ B^30 * B^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 3)
    _ = B^33 := (pow_add B 30 3).symm

theorem eval_columns (U : (Fin d → ℚ) →ₗ[ℚ] V) (z : Fin d → ℤ) :
    U (Short.rat z) = ∑ j, z j • U (Pi.single j 1) := by
  have he : Short.rat z = ∑ j, (z j : ℚ) • (Pi.single j 1 : Fin d → ℚ) := by
    ext j
    simp [Short.rat, Finset.sum_apply, Pi.single_apply]
  rw [he,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, Int.cast_smul_eq_zsmul]

/-- Explicit columns and polynomial bit bound for the common integral
box on a popular subset of the original base points. -/
theorem common_label_box_columns (E : Box H → Prop) (q : Idx → H → V)
    (U : (Fin d → ℚ) →ₗ[ℚ] V) (B : ℕ) (hB : 2 ≤ B) (hd : d ≤ B)
    (hbox : ∀ u, E u → ∀ i, RationalBox B U (q i (vertex i u)))
    {K : ℝ} (hk : 2 ≤ K) (hE : size H^4/K ≤ num E)
    (halt : ∀ u, E u → IntegralBox B U (alt (fun i => q i (vertex i u)))) :
    ∃ (W : Fin d → V) (S : Finset H), size H/K^11 ≤ len S ∧
      ∀ x ∈ S, (∃ t : Trip H, E (x,t)) ∧
        ∃ z : Fin d → ℤ, (∀ j, (z j).natAbs ≤ 2^(B^33)) ∧ q base x = ∑ j, z j • W j := by
  obtain ⟨W,hW⟩ := common_label_box E q U B (by omega) hd hbox hk hE halt
  let P := fun x => (∃ t : Trip H, E (x,t)) ∧ IntegralBox (boxBits B) W (q base x)
  refine ⟨fun j => W (Pi.single j 1), @Finset.filter H P (fun _ => Classical.propDecidable _) univ, hW, ?_⟩
  intro x hx
  simp only [mem_filter] at hx
  obtain ⟨ht,z,hz,he⟩ := hx.2
  exact ⟨ht,z,fun j => (hz j).trans (Nat.pow_le_pow_right (by decide) (boxBits_le hB)),
    he.trans (eval_columns W z)⟩

#print axioms boxBits_le
#print axioms common_label_box_columns
end Cyclic.Denom
end
