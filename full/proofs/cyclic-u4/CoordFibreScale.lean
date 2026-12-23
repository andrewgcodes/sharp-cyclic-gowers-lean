import CoordFibreMotion
import DescentDefs

/-! Dyadic size bounds and the descriptor for a given linear realization. -/
noncomputable section
namespace Cyclic.Coord.Fibre
open Resolution Gowers
open Gowers.Glue (X DistFn cosine)
set_option autoImplicit false
variable {d m p j : ℕ}

def bound (m : ℕ) := 1024*(m+1)
def scale (d m : ℕ) := 8*(2+4*(d:ℝ)*2^m)*((2+(dim d:ℝ))^24)^4 * ((2+(dim d:ℝ))^24)^4

lemma scale_one (d m : ℕ) : 1 ≤ scale d m := by
  have h : 1 ≤ ((2+(dim d:ℝ))^24)^4 := one_le_pow₀ (one_le_pow₀ (by linarith))
  have h' : 1 ≤ 8*(2+4*(d:ℝ)*2^m) := by
    have hn : 0 ≤ 4*(d:ℝ)*2^m := by positivity
    linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h' h) h

lemma dim_le_bound (hd : d ≤ m) : dim d ≤ bound m := by rw [dim_eq,bound]; omega

lemma scale_le (hd : d ≤ m) : scale d m ≤ 2^bound m := by
  have hm : (d:ℝ) ≤ 2^m := by exact_mod_cast hd.trans (show m < 2^m from Nat.lt_two_pow_self).le
  have h1 : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have h2 : 1 ≤ (2:ℝ)^m * 2^m := one_le_mul_of_one_le_of_one_le h1 h1
  have ha : 8*(2+4*(d:ℝ)*2^m) ≤ (2:ℝ)^(2*m+6) := by
    rw [pow_add,pow_mul',sq]
    linarith only [h2,mul_le_mul_of_nonneg_right hm (show 0 ≤ (2:ℝ)^m by positivity)]
  have hb : 2 + (dim d:ℝ) ≤ 2^(m+4) := by
    rw [pow_add,dim_eq]
    push_cast
    linarith only [h1,hm]
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ 2 + (dim d:ℝ)) hb 24
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ (2 + (dim d:ℝ))^24) hc 4
  calc
    _ ≤ (2:ℝ)^(2*m+6)*((2^(m+4))^24)^4*((2^(m+4))^24)^4 := by
      exact mul_le_mul (mul_le_mul ha he (by positivity) (by positivity)) he (by positivity)
        (by positivity)
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      unfold bound
      omega

namespace Base
variable (Y : Base d)

lemma controls (h : Y.G.PresentationHeight 1) :
    Y.G.Control ((2+(dim d:ℝ))^24) ∧ Y.H.Control ((2+(dim d:ℝ))^24) := by
  have hh : (d:ℝ) ≤ dim d := by exact_mod_cast (show d ≤ dim d by rw [dim_eq]; omega)
  constructor
  · exact (Control.control_explicit _ _ 1 le_rfl h).mono
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _)
  exact (Control.control_explicit _ _ 1 le_rfl (Y.height h)).mono
    (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _)

lemma fibre (h : Y.G.PresentationHeight 1) (p : ℕ) (L : Vec d →ₗ[ℝ] ℝ)
    (g : Vec d) (hg : ‖g‖ ≤ (2:ℝ)^m) (hL : IsZ ((p:ℝ) * L g)) (t s : ℝ)
    (ht : |t| ≤ 1) :
    |(e (t*(p*L g))).re - (e (s*(p*L g))).re| ≤ scale d m *
      Y.H.dist (Y.point (rounded p L) t g) (Y.point (rounded p L) s g) := by
  let C := (2+(dim d:ℝ))^24
  let K := 8*(2+4*(d:ℝ)*2^m)
  let ε := Y.H.dist (Y.point (rounded p L) t g) (Y.point (rounded p L) s g)
  have hε : 0 ≤ ε := Y.H.dist_nonneg _ _
  have hK : 2 ≤ K := by
    unfold K
    linarith [show 0 ≤ 4*(d:ℝ)*2^m by positivity]
  have hk : 0 ≤ K := by linarith
  obtain ⟨hG,hH⟩ := Y.controls h
  have hc : 1 ≤ C^4 := one_le_pow₀ hG.one
  have hc' : 0 < C^4 := zero_lt_one.trans_le hc
  change _ ≤ K * C^4 * C^4 * ε
  rw [mul_assoc _ _ ε,mul_assoc]
  rcases lt_or_ge (C^4*(C^4*ε)) 1 with hs|hs
  · have hm := (le_mul_of_one_le_left (mul_nonneg hc'.le hε) hc).trans_lt hs
    obtain ⟨a,ha,hle⟩ := hH.steps.displacement (x := Y.point (rounded p L) t g)
      (y := Y.point (rounded p L) s g) hm
    have he := Y.one_step hG L p hL hg ht ha
      ((mul_le_mul_of_nonneg_left hle hc'.le).trans_lt hs)
    rw [abs_sub_comm]
    exact he.trans (mul_le_mul_of_nonneg_left (hle.trans
      (le_mul_of_one_le_left (mul_nonneg hc'.le hε) hc)) hk)
  · rw [e_cos,e_cos]
    apply (abs_sub _ _).trans
    exact (add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans
      ((by linarith : 1+1 ≤ K).trans (le_mul_of_one_le_right hk hs))

end Base

variable [NeZero p]

lemma time_phase (y : ZMod p) (z : ℝ) : time y * (p*z) = z * y.val := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [time,← mul_assoc,div_mul_cancel₀ _ hp,mul_comm]

theorem distance {f : X p j → ℝ} (h : Descent.Realization m f) (i : Fin (j+1)) :
    ∃ ρ : DistFn p (j+1), Distance (bound m) ρ ∧ ∀ a, IsZ ((p:ℝ) * f a) →
      ∀ y y' : ZMod p, |(e (f a * y.val)).re - (e (f a * y'.val)).re| ≤
        ρ (Glue.axis i a y) (Glue.axis i a y') := by
  obtain ⟨d,hd,G,hw,hh,r,hr,hb,L,he⟩ := h
  let Y : Base d := ⟨G,hw⟩
  let q := Y.map (rounded p L) i r
  let ρ := fun x y => scale d m * Y.H.dist (q x) (q y)
  have hheight : Y.H.PresentationHeight (2^bound m) := by
    intro u v w
    exact (Y.height hh u v w).trans (by exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))))
  refine ⟨ρ,⟨_,dim_le_bound hd,_,hheight,q,Y.polynomial (rounded_integral p L) i hr,
    scale d m,scale_one d m,scale_le hd,fun _ _ => rfl⟩,?_⟩
  intro a ha y y'
  rw [he] at ha ⊢
  have ht := time_range y
  have hv := Y.fibre hh p L (r a) (hb a) ha (time y) (time y')
    (by rw [abs_of_nonneg ht.1]; exact ht.2.le)
  simpa only [ρ,q,Base.map_axis,time_phase] using hv

#print axioms Base.fibre
#print axioms distance
end Cyclic.Coord.Fibre
