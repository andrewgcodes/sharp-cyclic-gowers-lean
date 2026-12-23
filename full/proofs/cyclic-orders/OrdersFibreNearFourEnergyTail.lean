import OrdersFibreNearFourEnergyMax

/-! If a point of a maximizing piece has displacement above three
times a threshold, any additive relation through it contains a second
point above the threshold. This squares the ordinary density bound. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
namespace Energy
open Cube (len len_pos len_nonneg len_mono)
open Fourier (power signal)
variable {G : Type} [AddCommGroup G] [Fintype G]
  {A B C D S T X Y : Finset (Fourier.Char G)}


lemma shrink_bound {a x y e u v q : ℝ}
    (ha : 0 < a) (hx : 0 < x) (_hy : 0 ≤ y) (he : 0 < e) (_hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : e*x ≤ 4*q*a) (h₂ : q^4 ≤ 3^4 * (u*v*(e*e)))
    (h₃ : u^3*a^8 ≤ e^3*x^8) (h₄ : v^3*a^8 ≤ e^3*y^8) :
    x*a ≤ 1728*y^2 := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < e^12*x^8)
  calc
    _ = (e*x)^12*a^4 := by ring
    _ ≤ (4*q*a)^12*a^4 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity)
    _ = 4^12*(q^4)^3*a^16 := by ring
    _ ≤ 4^12*(3^4*(u*v*(e*e)))^3*a^16 := by gcongr
    _ = (1728:ℝ)^4*e^6*((u^3*a^8)*(v^3*a^8)) := by ring
    _ ≤ 1728^4*e^6*((e^3*x^8)*(e^3*y^8)) := by gcongr
    _ = _ := by ring

lemma Optimal.shrink (hA : Optimal A) (hX : X ⊆ A) (hY : Y ⊆ A)
    (h : quad X (A \ Y) (A \ Y) (A \ Y) = 0) : len X * len A ≤ 1728 * len Y ^ 2 := by
  rcases X.eq_empty_or_nonempty with h₀|h₀
  · rw [h₀,len,card_empty,Nat.cast_zero,zero_mul]
    positivity
  exact shrink_bound (len_pos hA.nonempty) (len_pos h₀) (len_nonneg Y)
    (pos hA.nonempty) (nn _ _ _ _) (nn _ _ _ _) (hA.density hX) (mixed_tail hY h)
    (hA.best X hX) (hA.best Y hY)

def far (A : Finset (Fourier.Char G)) (w : G) (t : ℝ) :=
  A.filter (fun x => t < ‖x w - 1‖)

lemma disp_sub (x y : Fourier.Char G) (w : G) :
    ‖(x-y) w - 1‖ ≤ ‖x w - 1‖ + ‖y w - 1‖ := by
  have he : ((x-y) w - 1) * y w = x w - y w := by
    rw [sub_mul,one_mul,← AddChar.add_apply,sub_add_cancel]
  rw [← mul_one ‖_ - 1‖,← y.norm_apply w,← norm_mul,he]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans_eq (by rw [norm_sub_rev 1])

lemma disp_add (x y : Fourier.Char G) (w : G) :
    ‖(x+y) w - 1‖ ≤ ‖x w - 1‖ + ‖y w - 1‖ := by
  rw [AddChar.add_apply]
  have h := norm_sub_le_norm_sub_add_norm_sub (x w * y w) (y w) 1
  rwa [show x w*y w - y w = (x w-1)*y w by ring,norm_mul,y.norm_apply,mul_one] at h

lemma far_quad (A : Finset (Fourier.Char G)) (w : G) (t : ℝ) :
    let R := A \ far A w t
    quad (far A w (3*t)) R R R = 0 := by
  intro R
  have h (u) (hu : u ∈ R) : ‖u w - 1‖ ≤ t := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hu
    exact le_of_not_gt fun ht => hb (mem_filter.mpr ⟨ha,ht⟩)
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
    sum_eq_zero fun z hz => sum_eq_zero fun v hv => if_neg ?_
  intro he
  have hxy : x = z+v-y := by rw [← he,add_sub_cancel_right]
  have he' := (mem_filter.mp hx).2
  change 3*t < ‖x w-1‖ at he'
  rw [hxy] at he'
  linarith only [he',h y hy,h z hz,h v hv,disp_add z v w,disp_sub (z+v) y w]

lemma tail (hA : Optimal A) (w : G) (t : ℝ) :
    len (far A w (3*t)) * len A ≤ 1728 * len (far A w t)^2 :=
  hA.shrink (filter_subset _ _) (filter_subset _ _) (far_quad A w t)

lemma iteration (hA : Optimal A) (w : G) (t : ℝ) (h : 4096 * len (far A w t) ≤ len A)
    (i : ℕ) :
    2048 * len (far A w (3^i*t)) ≤ len A * (1/2)^(2^i) := by
  induction i with
  | zero => rw [pow_zero,one_mul,pow_zero,pow_one]; linarith
  | succ i ih =>
    have hp := len_pos hA.nonempty
    have hh := tail hA w (3^i*t)
    have h₀ := len_nonneg (far A w (3^i*t))
    have hq := pow_le_pow_left₀ (by positivity) ih 2
    rw [pow_succ' (3:ℝ),mul_assoc,pow_succ (2:ℕ),pow_mul]
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hh,hq,sq_nonneg (len (far A w (3^i*t)))]

#print axioms Optimal.shrink
#print axioms iteration
end Energy
end Cyclic.Orders.NearFour
end
