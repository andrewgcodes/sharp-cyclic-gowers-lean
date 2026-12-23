import OrdersDescentExactFourGuard

/-! A compatible collection of real targets has an extension to
the whole cyclic group. The section and its amplitude agree exactly
on short translates of every target. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Guard
open Nil (integral)
open scoped Classical
set_option autoImplicit false
variable {p d : ℕ} {C ρ : ℝ} {S : Set (Vec d)} {F u : ZMod p → Vec d}

lemma Compatible.unique (hs : Compatible S ρ) {v w : Vec d}
    (hv : Close S (4*ρ) v) (hw : Close S (4*ρ) w)
    (he : integral (w-v)) (hp : 0 ≤ ρ) : w = v := by
  obtain ⟨a,ha,hva⟩ := hv
  obtain ⟨b,hb,hwb⟩ := hw
  have hi : integral (b-a-((b-w)-(a-v))) := by convert he using 1; abel
  rw [norm_sub_rev] at hva hwb
  have heq := hs a ha b hb _ hi ((norm_sub_le _ _).trans (by linarith))
  have hh : w-v = 0 := by
    calc
      _ = (b-a)-((b-w)-(a-v)) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  exact sub_eq_zero.mp hh

def Selects (S : Set (Vec d)) (ρ : ℝ) (F u : ZMod p → Vec d) :=
  ∀ x, integral (u x-F x) ∧
    ∀ y, integral (y-F x) → Close S (4*ρ) y → u x = y

lemma select (hs : Compatible S C⁻¹) (hC : 4 ≤ C)
    (hb : ∀ a ∈ S, ‖a‖ ≤ C/2) (F : ZMod p → Vec d) :
    ∃ u, Selects S C⁻¹ F u ∧ ∀ x, ‖u x‖ ≤ C := by
  have hp : 0 < C := by linarith
  have h (x) : ∃ v, (integral (v-F x) ∧
      ∀ y, integral (y-F x) → Close S (4*C⁻¹) y → v = y) ∧ ‖v‖ ≤ C := by
    by_cases hc : ∃ v, integral (v-F x) ∧ Close S (4*C⁻¹) v
    · obtain ⟨v,hi,hv⟩ := hc
      refine ⟨v,⟨hi,fun w hw h' => hs.unique h' hv (by simpa using hi.sub hw)
        (by positivity)⟩,?_⟩
      obtain ⟨a,ha,he⟩ := hv
      have h1 : 4*C⁻¹ ≤ 1 := by rw [← div_eq_mul_inv,div_le_iff₀ hp]; simpa using hC
      exact (norm_le_norm_sub_add v a).trans (by linarith [hb a ha])
    exact ⟨wrap (F x),⟨wrap_int _,fun y hi hy => (hc ⟨y,hi,hy⟩).elim⟩,
      (wrap_bound _).trans (by linarith)⟩
  choose u hu hb using h
  exact ⟨u,hu,hb⟩

lemma Selects.local_eq (h : Selects S C⁻¹ F u) (hp : 0 < C)
    {x y : ZMod p} {z : Vec d} (hi : integral (u y-u x-z))
    (hz : C*‖z‖ < 1) (hx : 0 < taper S C (u x)) : u y-u x=z := by
  obtain ⟨a,ha,hxa⟩ := taper_close hp hx
  have h1 : ‖z‖ < C⁻¹ := by rwa [← one_div,lt_div_iff₀ hp,mul_comm]
  have h2 : integral (u x+z-F y) := by convert (h y).1.sub hi using 1; abel
  have h3 : ‖u x+z-a‖ ≤ 4*C⁻¹ := by
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith [inv_pos.mpr hp])
  exact sub_eq_iff_eq_add'.mpr ((h y).2 _ h2 ⟨_,ha,h3⟩)

lemma Selects.compare (h : Selects S C⁻¹ F u) (hp : 0 < C)
    {x y : ZMod p} {z : Vec d} (hi : integral (u y-u x-z)) :
    taper S C (u x) ≤ taper S C (u y) + C*‖z‖ := by
  by_cases hsmall : C*‖z‖ < 1
  · by_cases hx : 0 < taper S C (u x)
    · simpa only [h.local_eq hp hi hsmall hx] using taper_move (S:=S) hp.le (u x) (u y)
    exact (le_of_not_gt hx).trans (add_nonneg (taper_ge _ _ _) (by positivity))
  exact (taper_le _ _ _).trans ((le_of_not_gt hsmall).trans (le_add_of_nonneg_left (taper_ge _ _ _)))

lemma Selects.stable (h : Selects S C⁻¹ F u) (hp : 0 < C)
    (hf : AffineLift F) (hb : ∀ x, ‖u x‖ ≤ C) :
    Stable C u (fun x => taper S C (u x)) := by
  refine ⟨affine hf (fun x => (h x).1),hb,fun x => ?_,fun x y z hi => ?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (taper_ge _ _ _)]
    exact taper_le _ _ _
  have hneg : integral (u x - u y - -z) := by convert ineg hi using 1; abel
  have hx := h.compare hp hi
  have hy := h.compare hp hneg
  rw [norm_neg] at hy
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (taper_ge _ _ _)]
  refine ⟨⟨by linarith,by linarith⟩,or_iff_not_imp_right.mpr fun hle => ?_⟩
  exact h.local_eq hp hi ((lt_of_not_ge hle).trans_le (taper_le _ _ _))
    (lt_of_le_of_lt (by positivity) (lt_of_not_ge hle))

theorem extend (hs : Compatible S C⁻¹) (hC : 4 ≤ C)
    (hb : ∀ a ∈ S, ‖a‖ ≤ C/2) (hf : AffineLift F) :
    ∃ (u : ZMod p → Vec d) (w : ZMod p → ℂ), Stable C u w ∧
      (∀ x, integral (u x-F x)) ∧
      ∀ x (a : Vec d), a ∈ S → ∀ z : Vec d, integral (a+z-F x) → ‖z‖ ≤ C⁻¹ →
        u x = a+z ∧ w x = 1 := by
  have hp : 0 < C := by linarith
  obtain ⟨u,hu,hu'⟩ := select hs hC hb F
  refine ⟨u,_,hu.stable hp hf hu',fun x => (hu x).1,fun x a ha z hi hz => ?_⟩
  have hd : ‖a+z-a‖ ≤ C⁻¹ := by simpa using hz
  have he := (hu x).2 _ hi ⟨a,ha,hd.trans (by linarith [inv_pos.mpr hp])⟩
  refine ⟨he,?_⟩
  rw [he,taper_at ha ((mul_le_mul_of_nonneg_left hd hp.le).trans_eq (mul_inv_cancel₀ hp.ne')),
    Complex.ofReal_one]

#print axioms extend
end Cyclic.Orders.NearFour.Exact.Guard
end
