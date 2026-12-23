import U3PartnersSpectrum

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Predict
open Cube (len)
open Cyclic.Gowers (chi spectrum autocorrR hat)
set_option autoImplicit false
variable {n a b c d k p : ℕ} [NeZero p] {D E S T : Finset (ZMod p)}
  {V : Type} [AddCommGroup V] [DecidableEq V] {f : ZMod p → V}
  {γ : Fin d → ZMod p} {r : ℝ}

open Cyclic.Gowers (norm_chi chi_add chi_zero)

def diff (γ : Fin d → ZMod p) (x : ZMod p) : Fin d → ℂ := fun i => chi (γ i) x - 1
def radius (γ : Fin d → ZMod p) (x : ZMod p) := ‖diff γ x‖

lemma chi_dist (t x y : ZMod p) : ‖chi t (x-y)-1‖ = ‖chi t x-chi t y‖ := by
  rw [← one_mul ‖chi t (x-y)-1‖,← norm_chi t y,← norm_mul,mul_sub,mul_one,
    ← chi_add,add_sub_cancel]

lemma radius_sub (γ : Fin d → ZMod p) (x y : ZMod p) :
    radius γ (x-y) = ‖diff γ x - diff γ y‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [diff,Pi.sub_apply,sub_sub_sub_cancel_right,chi_dist] using
      norm_le_pi_norm (diff γ x - diff γ y) i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [diff,Pi.sub_apply,sub_sub_sub_cancel_right,chi_dist] using
      norm_le_pi_norm (diff γ (x-y)) i

lemma radius_zero (γ : Fin d → ZMod p) : radius γ 0 = 0 := by
  rw [radius,norm_eq_zero]; funext i; simp [diff]

lemma radius_le {x y : ZMod p} (hr : 0 ≤ r)
    (h : ∀ i, ‖chi (γ i) x - chi (γ i) y‖ ≤ r) : radius γ (x-y) ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  rw [diff,chi_dist]
  exact h i

def tile (r x : ℝ) : ℤ := ⌊4*x/r⌋
def codes (d : ℕ) :=
  Fintype.piFinset (fun _ : Fin d => Icc (-4:ℤ) 3 ×ˢ Icc (-4:ℤ) 3)

def code (γ : Fin d → ZMod p) (r : ℝ) (x : ZMod p) (i : Fin d) :=
  (tile r (diff γ x i).re, tile r (diff γ x i).im)

lemma codes_card (d : ℕ) : (codes d).card = 64^d := by
  simp only [codes,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,card_product,
    Int.card_Icc]
  rfl

lemma tile_mem (hr : 0 < r) {x : ℝ} (hx : |x| < r) : tile r x ∈ Icc (-4:ℤ) 3 := by
  rw [mem_Icc,tile,Int.le_floor,show (3:ℤ) = 4-1 by norm_num,Int.le_sub_one_iff,Int.floor_lt,
    le_div_iff₀ hr,div_lt_iff₀ hr]
  obtain ⟨h,h'⟩ := abs_lt.mp hx
  norm_num
  constructor <;> linarith

lemma code_mem (hr : 0 < r) {x : ZMod p} (hx : radius γ x < r) : code γ r x ∈ codes d := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hh := (norm_le_pi_norm (diff γ x) i).trans_lt hx
  exact mem_product.mpr ⟨tile_mem hr ((Complex.abs_re_le_norm _).trans_lt hh),
    tile_mem hr ((Complex.abs_im_le_norm _).trans_lt hh)⟩

lemma tile_small (hr : 0 < r) {x y : ℝ} (h : tile r x = tile r y) : |x-y| ≤ r/4 := by
  unfold tile at h
  have h₁ := Int.floor_le (4*x/r)
  have h₂ := Int.lt_floor_add_one (4*x/r)
  rw [h] at h₁ h₂
  have h₃ := Int.floor_le (4*y/r)
  have h₄ := Int.lt_floor_add_one (4*y/r)
  rw [le_div_iff₀ hr] at h₁ h₃
  rw [div_lt_iff₀ hr] at h₂ h₄
  rw [abs_le]
  constructor <;> linarith

lemma code_small (hr : 0 < r) {x y : ZMod p} (h : code γ r x = code γ r y) :
    radius γ (x-y) ≤ r/2 := by
  rw [radius_sub,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  obtain ⟨hre,him⟩ := Prod.mk.inj (congrFun h i)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Pi.sub_apply,Complex.sub_re,Complex.sub_im]
  exact (add_le_add (tile_small hr hre) (tile_small hr him)).trans_eq (by ring)

def outer (γ : Fin d → ZMod p) (r : ℝ) := univ.filter (fun x => radius γ x < r)
def inner (γ : Fin d → ZMod p) (r : ℝ) := univ.filter (fun x => radius γ x ≤ r/2)

/-- A relative covering bound on the actual image of the cyclic group.
It is uniform in the radius, including when some characters coincide. -/
theorem packing (γ : Fin d → ZMod p) (hr : 0 < r) :
    mass (outer γ r) ≤ mass (inner γ r) * 64^d := by
  have h (v) (_ : v ∈ codes d) :
      ((outer γ r).filter (fun x => code γ r x = v)).card ≤ (inner γ r).card := by
    let F := (outer γ r).filter (fun x => code γ r x = v)
    by_cases hf : F.Nonempty
    · obtain ⟨x,hx⟩ := hf
      apply card_le_card_of_injOn (fun y => y-x) _
        (show Set.InjOn (fun y => y-x) (↑F) from sub_left_injective.injOn)
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,code_small hr
        ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)⟩
    · change F.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp hf,card_empty]
      exact Nat.zero_le _
  have hc := card_le_mul_card_image_of_maps_to (f := code γ r)
    (s := outer γ r) (fun x hx => code_mem hr (mem_filter.mp hx).2) _ h
  rw [codes_card] at hc
  rw [mass,mass,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold len
  exact_mod_cast hc

#print axioms packing

end Cyclic.U3.Predict
end
