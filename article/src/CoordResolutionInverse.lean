import CoordResolutionLocal

/-! Recovery of a small displacement using the lattice and coordinate projection. -/
noncomputable section
namespace Cyclic.Coord.Resolution
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {M C R : ℝ} {x y : Vec d}

abbrev V (d : ℕ) := U d 1
abbrev vdim (d : ℕ) := dim d 1
abbrev ι (G : Model d) := theta G 1
def ret (G : Model d) (u : Vec (vdim d)) := project G (read u 0)

@[simp] lemma read_iota (G : Model d) (x : Vec d) (t : Fin 1) :
    read ((ι G).toFun x) t = embed G x := by
  have ht : t.val = 0 := by omega
  rw [ι,theta_read,ht]
  rfl

@[simp] lemma ret_left (G : Model d) (x : Vec d) : ret G ((ι G).toFun x) = x := by
  rw [ret, read_iota,project_embed]

lemma ret_int (G : Model d) {u : Vec (vdim d)} (hu : integral u) : integral (ret G u) :=
  project_integral G ((integer_iff _).mp hu 0)

lemma ret_norm (G : Model d) (u : Vec (vdim d)) : ‖ret G u‖ ≤ ‖u‖ :=
  project_small G (norm_nonneg u) ((small_iff u (norm_nonneg u)).mp le_rfl 0)

lemma ret_sub (G : Model d) (u v : Vec (vdim d)) : ‖ret G u - ret G v‖ ≤ ‖u-v‖ := by
  have he : ret G u - ret G v = ret G (u-v) := by
    ext i
    by_cases h : G.w i = 1 <;> simp [ret,project,read,h]
  rw [he]
  exact ret_norm _ _

lemma sectionNeg_norm (G : Model d) (u : Vec d) : ‖sectionNeg G u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr (fun i => ?_)
  by_cases h : G.w i = 1
  · simpa [sectionNeg,hor,h] using norm_le_pi_norm u i
  simp [sectionNeg,hor,h]

lemma P_sub (hG : G.Control M) (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (r : Fin d) {u : Vec d} (hu : ‖u‖ ≤ R) :
    |P G x r u - P G y r u| ≤ M * R^2 * ‖x-y‖ := by
  have hM := hG.pos
  by_cases e : G.w r = 1
  · simp [P,vert,e]; positivity
  have hs := (sectionNeg_norm G u).trans hu
  have h := hG.mul_sub _ hR _ _ _ _ hx hs hy hs
  simp only [sub_self,norm_zero,add_zero] at h
  simpa only [P,vert,if_neg e,Pi.sub_apply] using (abs_coord_le _ r).trans h

lemma iota_sub (hG : G.Control M) (hR : 2 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(ι G).toFun x - (ι G).toFun y‖ ≤ 4 * M * R^2 * ‖x-y‖ := by
  have hM := hG.pos
  have hr : 1 ≤ R := by linarith
  have h0 : ‖(0 : Vec d)‖ ≤ R := by rw [norm_zero]; linarith
  have ha (i : Fin d) : ‖axis i 1‖ ≤ R := by simpa [norm_axis] using hr
  have hab (i j : Fin d) : ‖axis i 1 + axis j 1‖ ≤ R :=
    (norm_add_le _ _).trans (by simp [norm_axis]; linarith)
  have hxy : ‖x-y‖ ≤ M * R^2 * ‖x-y‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hG.one (one_le_pow₀ hr))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  apply all_keys
  intro t s
  rw [Real.norm_eq_abs,Pi.sub_apply,← read_get ((ι G).toFun x),
    ← read_get ((ι G).toFun y),read_iota,read_iota]
  cases s with
  | X i =>
    by_cases hi : G.w i = 1
    · simp only [Block.get,embed,hor,if_pos hi]
      exact (abs_coord_le (x-y) i).trans (by linarith [norm_nonneg (x-y)])
    simp [Block.get,embed,hor,hi]; positivity
  | C r =>
    have h := P_sub hG hr hx hy r h0
    rw [P_zero,P_zero] at h
    exact h.trans (by linarith [norm_nonneg (x-y)])
  | B r i =>
    have h := abs_le.mp (P_sub hG hr hx hy r h0)
    have hi := abs_le.mp (P_sub hG hr hx hy r (ha i))
    simp only [Block.get,embed,first,abs_le]
    constructor <;> linarith [norm_nonneg (x-y)]
  | A r p =>
    induction p using Sym2.ind with
    | _ i j =>
      have h := abs_le.mp (P_sub hG hr hx hy r h0)
      have hi := abs_le.mp (P_sub hG hr hx hy r (ha i))
      have hj := abs_le.mp (P_sub hG hr hx hy r (ha j))
      have hij := abs_le.mp (P_sub hG hr hx hy r (hab i j))
      simp only [Block.get,embed,second_apply,abs_le]
      constructor <;> linarith

lemma iota_bound (hG : G.Control M) (hx : ‖x‖ ≤ 1) : ‖(ι G).toFun x‖ ≤ 16 * M := by
  have h := iota_sub (x := x) (y := 0) hG le_rfl (by linarith) (by simp)
  rw [Model.Hom.zero,sub_zero,sub_zero] at h
  have hM := hG.pos
  nlinarith

/-- The reciprocal scale at which the lattice of the ambient group is forced
back into the embedded subgroup. -/
def cost (M C : ℝ) := (1+4*M*(M^4+1)^2) * (C^4*(16*M)^8)

lemma cost_one (hM : 1 ≤ M) (hC : 1 ≤ C) : 1 ≤ cost M C := by
  have hM' := zero_lt_one.trans_le hM
  unfold cost
  apply one_le_mul_of_one_le_of_one_le
  · exact le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ (by linarith))

lemma image_gap (hG : G.Control M) (hx : ‖x‖ ≤ M^4) {ell : Vec (vdim d)}
    (hell : integral ell)
    (hs : (1+4*M*(M^4+1)^2) * ‖ell - (ι G).toFun x‖ < 1) :
    ell = (ι G).toFun (ret G ell) := by
  have hm := hG.pos
  have hml := one_le_pow₀ (n := 4) hG.one
  have he : ‖ret G ell - x‖ ≤ ‖ell - (ι G).toFun x‖ := by
    simpa only [ret_left] using ret_sub G ell ((ι G).toFun x)
  have hs' : ‖ell - (ι G).toFun x‖ < 1 :=
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))).trans_lt hs
  have hb : ‖ret G ell‖ ≤ M^4+1 := by linarith [norm_le_norm_sub_add (ret G ell) x]
  have hc := (iota_sub hG (by linarith : 2 ≤ M^4+1) hb (by linarith : ‖x‖ ≤ M^4+1)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  rw [norm_sub_rev] at hc
  apply sub_eq_zero.mp
  apply integral_small (hell.sub ((ι G).lattice _ (ret_int G hell)))
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((ι G).toFun x) _).trans_lt
  linarith

lemma local_bound (hG : G.Control M) (hV : (V d).Control C) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    {a : Vec (vdim d)} (ha : (V d).EquivMod ((V d).mul a ((ι G).toFun x)) ((ι G).toFun y))
    (hs : cost M C * ‖a‖ < 1) : G.dist x y ≤ ‖a‖ := by
  have hm := hG.pos
  have h1 := hG.one
  have hb : ‖a‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg _)
    (cost_one h1 hV.one)).trans hs.le
  have hr : 1 ≤ 16*M := by linarith
  let z := G.mul (G.inv y) x
  have hz : ‖z‖ ≤ M^4 := by
    have hi : ‖G.inv y‖ ≤ M := by simpa using hG.inv 1 le_rfl y hy
    exact (hG.mul M h1 _ _ hi (hx.trans h1)).trans_eq (by ring)
  let ell := (V d).motion ((ι G).toFun x) ((ι G).toFun y) a
  have hell : integral ell := Model.motion_integral ha
  have hd : ‖ell - (ι G).toFun z‖ ≤ C^4 * (16*M)^8 * ‖a‖ := by
    have h := hV.motion_diff hr (iota_bound hG hx) (iota_bound hG hy)
      (hb.trans hr) (show ‖(0 : Vec (vdim d))‖ ≤ 16*M by rw [norm_zero]; linarith)
    simpa only [ell,z,Model.motion,Model.zero_mul,sub_zero,Model.Hom.mul,Model.Hom.inv] using h
  have hgap := image_gap hG hz hell ((mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 1+4*M*(M^4+1)^2)).trans_lt (by rw [← mul_assoc]; exact hs))
  let b := G.mul (G.mul y (ret G ell)) (G.inv x)
  have he : (ι G).toFun b = a := by
    simp only [b,Model.Hom.mul,Model.Hom.inv,← hgap]
    exact (V d).motion_cancel _ _ _
  have hbx : G.EquivMod y (G.mul b x) := by
    rw [show G.mul b x = G.mul y (ret G ell) from G.inv_mul_cancel_right _ _]
    exact G.equiv_mul (ret_int G hell) _
  rw [G.dist_congr (.refl x) hbx]
  exact (G.dist_step _ _).trans (by simpa only [← he,ret_left] using ret_norm G a)

theorem local_inverse (hG : G.Control M) (hV : (V d).Control C)
    {a : Vec (vdim d)} (ha : (V d).EquivMod ((V d).mul a ((ι G).toFun x)) ((ι G).toFun y))
    (hs : cost M C * ‖a‖ < 1) : G.dist x y ≤ ‖a‖ := by
  obtain ⟨u,hu,hub⟩ := G.fundamental x
  obtain ⟨v,hv,hvb⟩ := G.fundamental y
  rw [G.dist_congr hu hv]
  exact local_bound hG hV hub.norm_le hvb.norm_le
    (Model.equiv_change ((ι G).equiv hu) ((ι G).equiv hv) ha) hs

#print axioms image_gap
#print axioms local_inverse
end Cyclic.Coord.Resolution
