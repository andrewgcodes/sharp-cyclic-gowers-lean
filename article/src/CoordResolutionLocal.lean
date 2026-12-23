import CoordResolutionMap
import CoordResolutionHeight

/-! Local quantitative geometry for a controlled polynomial law. -/
noncomputable section
namespace Cyclic.Coord.Model
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {C R : ℝ} {x y b c : Vec d}

lemma Control.pos (h : G.Control C) : 0 < C := zero_lt_one.trans_le h.one

lemma Control.steps (h : G.Control C) : G.StepBound (C^4) := by
  have hC := h.one
  have hc := h.pos
  have hC4 : C ≤ C^4 := by simpa using pow_le_pow_right₀ hC (show 1 ≤ 4 by decide)
  refine ⟨one_le_pow₀ hC,fun b x hb hx => ?_,fun b x hb hx => ?_⟩
  · have he := h.mul_sub 1 le_rfl b x 0 x hb hx (by simp) hx
    simp only [G.zero_mul,one_pow,mul_one,sub_zero,sub_self,norm_zero,add_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_right hC4 (norm_nonneg _))
  · have hi : ‖G.inv b‖ ≤ C := by simpa using h.inv 1 le_rfl b hb
    have hj : ‖G.inv b‖ ≤ C * ‖b‖ := by simpa using h.inv_sub 1 le_rfl b 0 hb (by simp)
    have he := h.mul_sub C hC (G.inv b) x 0 x hi (hx.trans hC)
      (by simpa using hc.le) (hx.trans hC)
    simp only [G.zero_mul,sub_zero,sub_self,norm_zero,add_zero] at he
    exact he.trans ((mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ C*C^2)).trans_eq
      (by ring))

def motion (G : Model d) (x y b : Vec d) := G.mul (G.inv y) (G.mul b x)

lemma motion_integral (h : G.EquivMod (G.mul b x) y) : integral (G.motion x y b) :=
  h.symm

lemma motion_cancel (G : Model d) (x y b : Vec d) :
    G.mul (G.mul y (G.motion x y b)) (G.inv x) = b := by simp [motion]

lemma Control.motion_diff (h : G.Control C) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) :
    ‖G.motion x y b - G.motion x y c‖ ≤ C^4 * R^8 * ‖b-c‖ := by
  have hC := h.pos
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have he := h.mul_sub (C * R^3) (one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ hR))
    _ _ _ _ (h.inv R hR y hy) (h.mul R hR b x hb hx)
    (h.inv R hR y hy) (h.mul R hR c x hc hx)
  have hd := h.mul_sub R hR b x c x hb hx hc hx
  simp only [sub_self,norm_zero,zero_add,add_zero] at he hd
  exact he.trans ((mul_le_mul_of_nonneg_left hd (by positivity :
    0 ≤ C * (C * R^3)^2)).trans_eq (by ring))

lemma equiv_change {x' y' : Vec d} (hx : G.EquivMod x x') (hy : G.EquivMod y y')
    (hb : G.EquivMod (G.mul b x) y) : G.EquivMod (G.mul b x') y' :=
  (hx.mul_left b).symm.trans (hb.trans hy)

/-- Injectivity of a short left displacement, uniformly over the compact quotient. -/
theorem Control.unique (h : G.Control C) (hb : G.EquivMod (G.mul b x) y)
    (hc : G.EquivMod (G.mul c x) y) (hs : C^4 * (‖b‖ + ‖c‖) < 1) : b = c := by
  obtain ⟨u,hxu,hu⟩ := G.fundamental x
  obtain ⟨v,hyv,hv⟩ := G.fundamental y
  have hb' := motion_integral (equiv_change hxu hyv hb)
  have hc' := motion_integral (equiv_change hxu hyv hc)
  have hl := (le_mul_of_one_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (one_le_pow₀ h.one : 1 ≤ C^4)).trans_lt hs
  have hn := h.motion_diff le_rfl hu.norm_le hv.norm_le
    (show ‖b‖ ≤ 1 by linarith [norm_nonneg c]) (show ‖c‖ ≤ 1 by linarith [norm_nonneg b])
  rw [one_pow,mul_one] at hn
  have he := integral_small (hb'.sub hc') (hn.trans_lt
    ((mul_le_mul_of_nonneg_left (norm_sub_le b c) (by have := h.pos; positivity)).trans_lt hs))
  rw [← G.motion_cancel u v b,← G.motion_cancel u v c,sub_eq_zero.mp he]

lemma Chain.map {e : ℕ} {H : Model e} (p : Hom G H)
    (hle : ∀ b, ‖p.toFun b‖ ≤ ‖b‖) {r : ℝ}
    (h : G.Chain (fun _ => True) x y r) :
    ∃ t, H.Chain (fun _ => True) (p.toFun x) (p.toFun y) t ∧ t ≤ r := by
  induction h with
  | refl => exact ⟨_,.refl _,le_rfl⟩
  | @step y r _ b _ ih =>
    obtain ⟨t,ht,hle'⟩ := ih
    rw [p.mul]
    exact ⟨_,ht.step (b := p.toFun b) trivial,add_le_add hle' (hle b)⟩
  | @back y r _ b _ ih =>
    obtain ⟨t,ht,hle'⟩ := ih
    rw [p.mul,p.inv]
    exact ⟨_,ht.back (b := p.toFun b) trivial,add_le_add hle' (hle b)⟩

lemma Hom.contraction {e : ℕ} {H : Model e} (p : Hom G H)
    (hle : ∀ b, ‖p.toFun b‖ ≤ ‖b‖) (x y : Vec d) :
    H.dist (p.toFun x) (p.toFun y) ≤ G.dist x y := by
  apply le_csInf (G.costs_nonempty x y)
  rintro r ⟨z,hz,he⟩
  obtain ⟨t,ht,hle'⟩ := hz.map p hle
  exact (H.dist_le_cost ⟨_,ht,p.equiv he⟩).trans hle'

#print axioms Control.steps
#print axioms Control.unique
#print axioms Hom.contraction
end Cyclic.Coord.Model
