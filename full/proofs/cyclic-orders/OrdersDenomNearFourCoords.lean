import OrdersDenomNearFourPacking
import OrdersShortNearFour

/-! Regular, possibly large, integral coordinates in the projected
lattice. Each coordinate is paired with the length of its own column. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Anchor
open Finset Module
open scoped Classical Pointwise
set_option autoImplicit false

variable {m d n r : ℕ} {S : Finset (Z d)} {u : Fin m → Z d}

lemma values_le {X Y Z : Type} [Fintype X] (f : X → Y) (g : X → Z)
    (h : ∀ x y, g x = g y → f x = f y) :
    (Cube.values f).card ≤ (Cube.values g).card := by
  have hs (y : ↥(Cube.values g)) : ∃ x, g x = y.val := by
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp y.property
    exact ⟨x,he⟩
  choose a ha using hs
  have ht : Cube.values f ⊆ univ.image (fun y => f (a y)) := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨⟨_,Cube.value_mem g x⟩,mem_univ _,h _ x (ha _)⟩
  exact (card_le_card ht).trans (card_image_le.trans_eq (by rw [card_univ,Fintype.card_coe]))

variable {H : Type} [AddCommGroup H] [Fintype H]

lemma regular_coords (hn : 2 ≤ n) {f : H → Z d} (hf : Regular n f)
    {z : H → Z m} (hz : ∀ x i, (z x i).natAbs ≤ 2^(2*n))
    (he : ∀ x, n.sqrt.factorial • f x = read u (z x))
    {dual : E u (cut n) →ₗ[ℝ] Vec r} {c : H → Z r}
    (hc : ∀ x i, dual (project u (cut n) (z x)) i = (c x i:ℝ)) : Regular n c := by
  apply le_trans _ hf
  apply values_le
  intro x y hxy
  have hr (w : H × H) : read u (defect z w) = n.sqrt.factorial • defect f w := by
    rw [defect,map_sub,map_add,← he,← he,← he,defect,smul_sub,smul_add]
  have hb (w : H × H) (i) : (defect z w i).natAbs ≤ 2^(2*n)+2^(2*n)+2^(2*n) := by
    dsimp only [defect,Pi.add_apply,Pi.sub_apply]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (hz _ i) (hz _ i))) (hz _ i))
  have hs : ∀ i, ((defect z x - defect z y) i).natAbs ≤ cut n := by
    intro i
    rw [Pi.sub_apply]
    refine ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hb x i) (hb y i))).trans ?_
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*n+3 ≤ 60*n by omega))
    rw [pow_add]; omega
  have hk := kill (u := u) (z := defect z x-defect z y) (by rw [map_sub,hr,hr,hxy,sub_self]) hs
  rw [map_sub,sub_eq_zero] at hk
  ext i
  have hh := congrFun (congrArg dual hk) i
  simp only [defect,map_sub,map_add,Pi.add_apply,Pi.sub_apply,hc] at hh
  simp only [defect,Pi.add_apply,Pi.sub_apply]
  exact_mod_cast hh

lemma width_product (hn : 2 ≤ n) (hd : d ≤ n) (h : Frame n S u) (hr : r ≤ 7*n)
    {β : Fin r → E u (cut n)} (hβ : ∀ i, β i ∈ lattice u (cut n))
    {dual : E u (cut n) →ₗ[ℝ] Vec r} (he : ∀ i j, dual (β j) i = if i = j then 1 else 0)
    {W : Fin r → ℕ} (hw : ∀ i, (W i:ℝ) * ‖β i‖ ≤ (2:ℝ)^(23*n)) :
    (∏ i, (1+W i)) ≤ 2^(141*n^2) := by
  let I := ∀ i, Fin (1+W i)
  let f (x : I) := ∑ i, (x i).val • β i
  have hδ (x : I) (i) : dual (f x) i = (x i).val := by
    simp [f,map_sum,Finset.sum_apply,he]
  have hi : Function.Injective f := by
    intro x y hxy
    ext i
    exact Nat.cast_injective (R := ℝ) (by rw [← hδ,← hδ,hxy])
  have hm (x : I) : f x ∈ lattice u (cut n) :=
    Submodule.sum_mem _ fun i _ => by rw [← natCast_zsmul]; exact Submodule.smul_mem _ _ (hβ i)
  have hb (x : I) : ‖f x‖ ≤ (cut n:ℝ) := by
    have h₁ (i : Fin r) (_ : i ∈ univ) : ‖(x i).val • β i‖ ≤ (2:ℝ)^(23*n) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by have := (x i).isLt;omega :
        (x i).val ≤ W i)) (norm_nonneg _)).trans (hw i)
    refine ((norm_sum_le _ _).trans (sum_le_sum h₁)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hs : r ≤ 2^(4*n) := msize hn (hr.trans (by nlinarith))
    have ht : r * 2^(23*n) ≤ cut n := by
      refine (Nat.mul_le_mul_right _ hs).trans ?_
      rw [← pow_add,cut]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast ht
  simpa only [I,Fintype.card_pi,Fintype.card_fin] using packing hn hd h f hi hm hb

theorem coordinates (hn : 2 ≤ n) (hd : d ≤ n) (h : Frame n S u)
    {f : H → Z d} (hf : Regular n f) {z : H → Z m}
    (hz : ∀ x i, (z x i).natAbs ≤ 2^(2*n)) (he : ∀ x, n.sqrt.factorial • f x = read u (z x)) :
    ∃ (r : ℕ) (β : Fin r → E u (cut n)) (W : Fin r → ℕ) (c : H → Z r),
      r ≤ 7*n ∧ (∀ i, β i ∈ lattice u (cut n)) ∧
      (∀ i, (W i:ℝ)*‖β i‖ ≤ (2:ℝ)^(23*n)) ∧ (∏ i, (1+W i)) ≤ 2^(141*n^2) ∧
      (∀ x i, (c x i).natAbs ≤ W i) ∧ Regular n c ∧
      ∀ x, project u (cut n) (z x) = ∑ i, c x i • β i := by
  let r := finrank ℝ (Submodule.span ℝ ((lattice u (cut n)) : Set (E u (cut n))))
  have hr : r ≤ 7*n := rank_bound hn hd h
  obtain ⟨β,dual,hβ,hint,hrec,_,hb,hδ⟩ := reduced (r := r) _ (discrete u (cut n)) rfl
  choose c hc using fun x => hint _ (project_mem u (cut n) (z x))
  choose a _ ha using fun i => univ.exists_max_image (fun x => (c x i).natAbs) univ_nonempty
  let W := fun i => (c (a i) i).natAbs
  have hw (i) : (W i:ℝ)*‖β i‖ ≤ (2:ℝ)^(23*n) := by
    rw [show (W i:ℝ) = |dual (project u (cut n) (z (a i))) i| by
      rw [hc,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]]
    refine (hb i _).trans ((mul_le_mul_of_nonneg_left
      (project_le u (cut n) (hz (a i))) (by positivity : (0:ℝ) ≤ 2^(3*r))).trans ?_)
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨r,β,W,c,hr,hβ,hw,width_product hn hd h hr hβ hδ hw,
    fun x i => ha i x (mem_univ _),regular_coords hn hf hz he hc,?_⟩
  intro x
  refine (hrec _ (Submodule.subset_span (project_mem u (cut n) (z x)))).trans ?_
  exact sum_congr rfl fun i _ => by rw [hc,Int.cast_smul_eq_zsmul]

#print axioms coordinates
end Cyclic.Orders.NearFour.Anchor
end
