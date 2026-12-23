import OrdersControlMultiForm

/-! Rounding multivariate binomial coefficients by right lattice
translations, one coordinate at a time. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}

open Period

lemma bin_bound (n : ℕ) {x : ℝ} (hx : ‖x‖ ≤ 1) : ‖bin n x‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bin_succ,norm_div,norm_mul,Real.norm_of_nonneg (show 0 ≤ (n:ℝ)+1 by positivity),
      div_le_iff₀ (by positivity),one_mul]
    have ht := (norm_sub_le x (n:ℝ)).trans (add_le_add_left hx ‖(n:ℝ)‖)
    simpa [add_comm] using (mul_le_of_le_one_left (norm_nonneg (x-n)) ih).trans ht

lemma mon_bound (n : A b) {x : Vec b} (hx : ‖x‖ ≤ 1) : ‖Bin.mon n x‖ ≤ 1 := by
  rw [Bin.mon,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) fun i _ =>
    bin_bound _ ((norm_le_pi_norm _ i).trans hx)

lemma mon_int (n : A b) {x : Vec b} (hx : integral x) : ∃ z : ℤ, Bin.mon n x = z := by
  choose m hm using hx
  choose l hl using fun i => bin_int (n i) (m i)
  exact ⟨∏ i, l i,by simp only [Bin.mon,hm,hl,Int.cast_prod]⟩

def size (b k : ℕ) := (Fintype.card (Bin.Index (flat b k)) : ℝ)

lemma round_one {f : Vec b → ℝ} (hf : (poly b).deg m f) (hm : m ≤ k) :
    ∃ r, (poly b).deg m r ∧ (∀ z, integral z → ∃ i : ℤ, r z = i) ∧
      ∀ x, ‖x‖ ≤ 1 → ‖f x + r x‖ ≤ size b k := by
  have h' : Bin.Form (flat b k) m f :=
    sub_poly (graded (flat b k)) (p := id) (Bin.Form.variable_at _) hf
  obtain ⟨a,ha,he⟩ := Bin.expansion h' (hm.trans (Nat.le_succ k))
  let c := fun i => -⌊a i⌋
  refine ⟨fun x => ∑ i, (c i:ℝ)*Bin.mon i.val x,?_,?_,?_⟩
  · apply (poly b).sum (f := fun i x => (c i:ℝ)*Bin.mon i.val x)
    intro i _
    by_cases h : m < Bin.grade (flat b k) i
    · simp only [c,he i h,Int.floor_zero,neg_zero,Int.cast_zero,zero_mul]
      exact (poly b).const _
    exact (poly b).scale _ ((poly b).mono
      (show wt i.val ≤ m by simpa [Bin.grade,Bin.weight,flat,wt] using le_of_not_gt h)
      (mon_deg i.val))
  · intro z hz
    choose l hl using fun i : Bin.Index (flat b k) => mon_int i.val hz
    exact ⟨∑ i, c i*l i,by simp only [hl,Int.cast_sum,Int.cast_mul]⟩
  intro x hx
  rw [ha,← sum_add_distrib]
  apply (norm_sum_le _ _).trans
  have hsum := sum_le_sum (s := univ) (f := fun i => ‖a i * Bin.mon i.val x +
    (c i:ℝ) * Bin.mon i.val x‖) (g := fun _ => (1:ℝ)) (fun i _ => by
      rw [← add_mul,show a i + c i = Int.fract (a i) by simp [c,Int.fract,sub_eq_add_neg],
        norm_mul,Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_one₀ (Int.fract_lt_one _).le (norm_nonneg _) (mon_bound _ hx))
  simpa [size] using hsum

variable {p : Vec b → Vec d}

lemma round_axis (hp : Reg G p) (i : Fin d) :
    ∃ q, Reg G q ∧ (∀ z, integral z → G.EquivMod (q z) (p z)) ∧
      (∀ t, ‖t‖ ≤ 1 → ‖q t i‖ ≤ size b G.step) ∧ ∀ j, j < i → ∀ t, q t j = p t j := by
  obtain ⟨r,hr,hz,he⟩ := round_one (hp i) (G.degree i)
  have ha : Reg G (fun t => axis i (r t)) := by
    intro j
    by_cases h : j = i
    · subst j
      simpa only [axis_self] using hr
    simp only [axis,if_neg h]
    exact (poly b).const _
  have hl (j : Fin d) (hj : j ≤ i) (t : Vec b) :
      G.mul (p t) (axis i (r t)) j = p t j + axis i (r t) j :=
    G.mul_low (G.level_one _) (G.axis_level i _) j (by have := G.sorted hj;omega)
  refine ⟨_,hp.mul ha,?_,?_,?_⟩
  · intro z hi
    obtain ⟨a,ha'⟩ := hz z hi
    exact (G.equiv_mul (by rw [ha'];exact axis_int _ _) _).symm
  · simpa only [hl i le_rfl,axis_self] using he
  intro j hj t
  rw [hl j hj.le,axis,if_neg hj.ne,add_zero]

theorem Reg.reduce (hp : Reg G p) :
    ∃ q γ, Reg G q ∧ Reg G γ ∧ (∀ z, integral z → integral (γ z)) ∧
      (∀ t, ‖t‖ ≤ 1 → ‖q t‖ ≤ size b G.step) ∧ ∀ t, G.mul (q t) (γ t) = p t := by
  have aux (l : ℕ) (hl : l ≤ d) :
      ∃ q, Reg G q ∧ (∀ z, integral z → G.EquivMod (q z) (p z)) ∧
        ∀ i : Fin d, i.val < l → ∀ t, ‖t‖ ≤ 1 → ‖q t i‖ ≤ size b G.step := by
    induction l with
    | zero => exact ⟨p,hp,fun _ _ => .refl _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ l ih =>
      obtain ⟨r,hr,hz,hb⟩ := ih (by omega)
      let i : Fin d := ⟨l,hl⟩
      obtain ⟨q,hq,hz',hi,hl'⟩ := round_axis hr i
      refine ⟨q,hq,fun z hz₀ => (hz' z hz₀).trans (hz z hz₀),fun j hj => ?_⟩
      rcases (show j ≤ i from Nat.le_of_lt_succ hj).eq_or_lt with h|h
      · subst j;exact hi
      simp only [hl' j h]
      exact hb j h
  obtain ⟨q,hq,hz,hb⟩ := aux d le_rfl
  exact ⟨q,_,hq,hq.inv.mul hp,hz,fun t ht =>
    (pi_norm_le_iff_of_nonneg (by unfold size; positivity)).mpr
      fun i => hb i i.isLt t ht,fun t => G.mul_inv_cancel ..⟩

#print axioms Reg.reduce
end Cyclic.Orders.Agreement.Multi
end
