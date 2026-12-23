import NetworkDilationAtoms
import ShortProjection

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

abbrev IMat (r d : ℕ) := Matrix (Fin r) (Fin d) ℤ

def mapQ (M : IMat r d) : Q d →ₗ[ℚ] Q r := (M.map (fun a => (a:ℚ))).mulVecLin

def mapT (M : IMat r d) : Tor d →+ Tor r :=
  AddMonoidHom.mk' (fun y i => ∑ j, M i j • y j) (by
    intro x y
    funext i
    simp only [Pi.add_apply,smul_add,sum_add_distrib])

lemma mapQ_apply (M : IMat r d) (x : Q d) (i : Fin r) :
    mapQ M x i = ∑ j, M i j • x j := by
  simp only [mapQ,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,zsmul_eq_mul]

lemma res_mapQ (M : IMat r d) (x : Q d) :
    res r (mapQ M x) = mapT M (res d x) := by
  funext i
  let f : ℚ →+ AddCircle (1:ℚ) :=
    AddMonoidHom.mk' (fun t => t) (fun x y => AddCircle.coe_add _ x y)
  change f (mapQ M x i) = ∑ j, M i j • f (x j)
  rw [mapQ_apply,map_sum]
  simp only [map_zsmul]

lemma mapQ_bound {M : IMat r d} (hM : ∀ i j, (M i j).natAbs ≤ m) {x : Q d}
    (hx : Bound B x) : Bound (d * (m * B)) (mapQ M x) := by
  intro i
  rw [mapQ_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, (m:ℚ)*B := by
      apply sum_le_sum
      intro j _
      rw [zsmul_eq_mul,abs_mul,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact mul_le_mul (Nat.cast_le.mpr (hM i j)) (hx j) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [nsmul_eq_mul]

variable [Module ℚ V]

lemma matrix_projection (D : Read d V) (L : ℕ) :
    ∃ (M : IMat d d) (D' : Read d V), (∀ i j, (M i j).natAbs ≤ Short.bound d L) ∧
      D = D'.comp (mapQ M) ∧ LinearMap.ker (mapQ M) = shortSpan (LinearMap.ker D) L := by
  let S := {c : Vec d | Bound L (rat c) ∧ rat c ∈ LinearMap.ker D}
  obtain ⟨b⟩ := Short.exists_pivot (fun v : ↥S => v.val)
    (fun v => (bound_rat_iff.mp v.property.1))
  obtain ⟨D',he⟩ := b.factor D (fun i => i.property.2)
  refine ⟨b.proj,D',b.proj_le,he,?_⟩
  unfold shortSpan hull
  rw [Set.image_eq_range]
  exact b.ker_proj

variable {A : Finset H}

lemma projected_zero (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (ht : T < p) (ha : Fintype.card H ≤ T * A.card)
    {W : Space d} (M : IMat r d) (hM : shortSpan W ((6*T+3)*B) ≤ LinearMap.ker (mapQ M))
    (hb : 0 ≤ B) (χ : H →+ Tor d)
    (h : On χ W B A) :
    (mapT M).comp χ = 0 := by
  apply char_vanish hp hann ht _ ha (c := 0)
  intro a ha'
  obtain ⟨x,hx,hbx,he⟩ := h a ha'
  have hz := LinearMap.mem_ker.mp (hM (kernel_at hb h ha hx hbx he))
  rw [AddMonoidHom.comp_apply,← he,← res_mapQ,hz,map_zero]

theorem simultaneous_projection (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (ht : T < p) (D : Read d V) (m : ℕ) :
    ∃ (M : IMat d d) (D' : Read d V),
      (∀ i j, (M i j).natAbs ≤ Short.bound d ((6*T+3)*m)) ∧ D = D'.comp (mapQ M) ∧
      ∀ (χ : H →+ Tor d) (A : Finset H), Fintype.card H ≤ T * A.card →
        On χ (LinearMap.ker D) m A → (mapT M).comp χ = 0 := by
  obtain ⟨M,D',hm,hd,hker⟩ := matrix_projection D ((6*T+3)*m)
  refine ⟨M,D',hm,hd,?_⟩
  intro χ A ha h
  apply projected_zero hp hann ht ha (W := LinearMap.ker D) M _ (Nat.cast_nonneg m) χ h
  rw [hker]
  push_cast
  exact le_rfl

theorem fibre_projection (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (ht : T < p) (D : Read d V) (m : ℕ) :
    ∃ (M : IMat d d) (D' : Read d V),
      (∀ i j, (M i j).natAbs ≤ Short.bound d ((6*T+3)*(m+m))) ∧ D = D'.comp (mapQ M) ∧
      ∀ (χ : H →+ Tor d) (z : H → Q d) (A : Finset H) (a : H), a ∈ A →
        Fintype.card H ≤ T * A.card → (∀ x ∈ A, D (z x) = D (z a)) →
        (∀ x ∈ A, Bound m (z x)) → (∀ x ∈ A, res d (z x) = χ x) →
        (mapT M).comp χ = 0 := by
  obtain ⟨M,D',hm,hd,h⟩ := simultaneous_projection hp hann ht D (m+m)
  refine ⟨M,D',hm,hd,?_⟩
  intro χ z A a ha hc hf hb he
  apply h χ (A.image (fun x => x-a)) (by rw [diff_shift]; exact hc)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  refine ⟨z x - z a,?_,?_,?_⟩
  · rw [LinearMap.mem_ker,map_sub,hf x hx,sub_self]
  · rw [Nat.cast_add]
    exact (hb x hx).sub (hb a ha)
  · rw [map_sub,he x hx,he a ha,map_sub]

#print axioms fibre_projection
#print axioms simultaneous_projection

end Cyclic.Network.Dilation
end
