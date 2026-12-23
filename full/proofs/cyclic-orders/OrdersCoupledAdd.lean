import OrdersCoupledLegal

/-! Clear the three local denominators at once to prove
that the graph classes add exactly on every legal triple.
The error bound grows only by their product. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}
variable {d : ℕ} {w : G → Vec m × Vec r} {x : G} {v : Vec m × Vec r}


lemma three {E : Type} [NormedAddCommGroup E] {R : ℝ} {a b c : E}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) (hd : d ≤ K^3) :
    ‖d • (c-(a+b))‖ ≤ 3*(K:ℝ)^3*R := by
  refine (norm_nsmul_le ..).trans ?_
  have h : ‖c-(a+b)‖ ≤ 3*R := by linarith [norm_sub_le c (a+b),norm_add_le a b]
  refine (mul_le_mul (Nat.cast_le.mpr hd) h (norm_nonneg _) (by positivity)).trans_eq ?_
  push_cast
  ring

theorem additive {x y : G}
    (hx : Legal π u K H x (w x)) (hy : Legal π u K H y (w y))
    (hz : Legal π u K H (x+y) (w (x+y))) :
    cls π u (3*K^4) (3*K^3*H) w (x+y) =
      cls π u (3*K^4) (3*K^3*H) w x + cls π u (3*K^4) (3*K^3*H) w y := by
  obtain ⟨a,ha,ha',A⟩ := hx.multiple
  obtain ⟨b,hb,hb',B⟩ := hy.multiple
  obtain ⟨c,hc,hc',C⟩ := hz.multiple
  let D := a*b*c
  have hd : D ≤ K^3 := by rw [pow_succ,sq];exact Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hc'
  have hd' : 1 ≤ D := Nat.mul_pos (Nat.mul_pos ha hb) hc
  obtain ⟨l,i,hl,el⟩ := A D (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  obtain ⟨s,j,hs,es⟩ := B D (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  obtain ⟨t,k,ht,et⟩ := C D (dvd_mul_left ..)
  let V := space π u (3*K^4) (3*K^3*H)
  have hrel : w (x+y) - (w x + w y) ∈ V := by
    apply (V.smul_mem_iff (Nat.cast_ne_zero.mpr (by omega : D ≠ 0) : (D:ℝ) ≠ 0)).mp
    rw [Nat.cast_smul_eq_nsmul]
    apply Submodule.subset_span
    refine ⟨t-(l+s),?_,?_,?_,?_⟩
    · rw [smul_sub,smul_add,et,el,es,map_sub,map_add]
      rfl
    · rw [smul_sub,smul_add,et,el,es]
      change read u (t-(l+s)) + π (k-(i+j)) = 0
      rw [map_sub,map_add,map_sub,map_add]
      rw [smul_add,hl,hs] at ht
      rw [show read u t - (read u l + read u s) + (π k - (π i + π j)) =
        (read u t + π k) - ((read u l + π i) + (read u s + π j)) by abel,ht,sub_self]
    · change ‖D • ((w (x+y)).1 - ((w x).1 + (w y).1))‖ ≤ _
      apply (three hx.1 hy.1 hz.1 hd).trans_eq
      push_cast
      ring
    exact three hx.2.1 hy.2.1 hz.2.1 hd
  rw [cls,cls,cls,←map_add,←sub_eq_zero,←map_sub,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  refine ⟨0,0,?_,?_⟩
  · change read u 0 + π 0 = x+y-(x+y)
    simp
  change w (x+y)-(w x+w y) - (realZ 0,0) ∈ V
  rw [map_zero,show ((0:Vec m),(0:Vec r)) = 0 from rfl,sub_zero]
  exact hrel

#print axioms additive

end Cyclic.Orders.Joint.Coupled
end
