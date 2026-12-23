import ControlPeriodReduce

/-! Uniform bounds for evaluating the two curves in the decoder. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false
variable {d k : ℕ} {G : Model d} {q : ℝ → Vec d} {s t : ℝ}

abbrev UnitI := Set.Icc (0 : ℝ) 1

lemma unit_abs (hs : s ∈ UnitI) : ‖s‖ ≤ 1 := by
  rw [Real.norm_of_nonneg hs.1]
  exact hs.2

lemma unit_sub (hs : s ∈ UnitI) {a : ℝ} (ha : 1 ≤ a) : ‖s-a‖ ≤ a := by
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [hs.1,hs.2]

lemma product_bound {a b r u : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ u) :
    ‖a*b‖ ≤ r*u := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

lemma bin_size (hs : s ∈ UnitI) : ‖bin s‖ ≤ 1 := by
  rw [bin,norm_div]
  rw [show ‖(2:ℝ)‖ = 2 by norm_num]
  linarith [product_bound (unit_abs hs) (unit_sub hs le_rfl)]

lemma tri_size (hs : s ∈ UnitI) : ‖tri s‖ ≤ 1 := by
  rw [tri,norm_div]
  rw [show ‖(6:ℝ)‖ = 6 by norm_num]
  linarith [product_bound (product_bound (unit_abs hs) (unit_sub hs le_rfl))
    (unit_sub hs (by norm_num : (1:ℝ) ≤ 2))]

lemma bin_diff (hs : s ∈ UnitI) (ht : t ∈ UnitI) : ‖bin s - bin t‖ ≤ ‖s-t‖ := by
  have he : bin s - bin t = (s*(s-t)+(s-t)*(t-1))/2 := by unfold bin; ring
  rw [he,norm_div]
  rw [show ‖(2:ℝ)‖ = 2 by norm_num]
  have hd : ‖s-t‖ ≤ ‖s-t‖ := le_rfl
  linarith [norm_add_le_of_le (product_bound (unit_abs hs) hd)
    (product_bound hd (unit_sub ht le_rfl))]

lemma tri_diff (hs : s ∈ UnitI) (ht : t ∈ UnitI) : ‖tri s - tri t‖ ≤ ‖s-t‖ := by
  have he : tri s - tri t = (bin s*(s-t) + (bin s - bin t)*(t-2))/3 := by unfold tri bin; ring
  rw [he,norm_div]
  rw [show ‖(3:ℝ)‖ = 3 by norm_num]
  have hd : ‖s-t‖ ≤ ‖s-t‖ := le_rfl
  linarith [norm_add_le_of_le (product_bound (bin_size hs) hd)
    (product_bound (bin_diff hs ht) (unit_sub ht (by norm_num : (1:ℝ) ≤ 2)))]

lemma interpolation {f : ℝ → ℝ} (hf : realGrade.deg k f) (hk : k ≤ 3) (hp : 1 ≤ k)
    (hv : ∀ i : ℕ, i ≤ k → |f i| ≤ 1) :
    ∃ a b c e : ℝ, (∀ u, f u = a + u*b + bin u*c + tri u*e) ∧
      ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 2 ∧ ‖c‖ ≤ 4 ∧ ‖e‖ ≤ 8 := by
  obtain ⟨A,B,C,E,h,_,hc,he⟩ := cubic hf hk
  have h0 : ‖f 0‖ ≤ 1 := by simpa using hv 0 (by omega)
  have h1 : ‖f 1‖ ≤ 1 := by simpa using hv 1 hp
  refine ⟨f 0,f 1 - f 0,f 2 - f 1 - (f 1 - f 0),
    f 3 - f 2 - (f 2 - f 1) - (f 2 - f 1 - (f 1 - f 0)),?_,h0,?_,?_,?_⟩
  · intro u
    simp only [h,bin,tri]
    ring
  · linarith [norm_sub_le_of_le h1 h0]
  · by_cases h2 : 2 ≤ k
    · have h2' : ‖f 2‖ ≤ 1 := by simpa using hv 2 h2
      linarith [norm_sub_le_of_le (norm_sub_le_of_le h2' h1) (norm_sub_le_of_le h1 h0)]
    have h' : f 2 - f 1 - (f 1 - f 0) = 0 := by
      simp only [h,hc (by omega),he (by omega)]; ring
    rw [h',norm_zero]; norm_num
  by_cases h3 : 3 ≤ k
  · have h2' : ‖f 2‖ ≤ 1 := by simpa using hv 2 (by omega)
    have h3' : ‖f 3‖ ≤ 1 := by simpa using hv 3 h3
    have h21 := norm_sub_le_of_le h2' h1
    linarith [norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le h3' h2') h21)
      (norm_sub_le_of_le h21 (norm_sub_le_of_le h1 h0))]
  have h' : f 3 - f 2 - (f 2 - f 1) - (f 2 - f 1 - (f 1 - f 0)) = 0 := by
    simp only [h,he (by omega)]; ring
  rw [h',norm_zero]; norm_num

structure Controlled (q : ℝ → Vec d) : Prop where
  size : ∀ {s : ℝ}, s ∈ UnitI → ‖q s‖ ≤ 16
  lip : ∀ {s t : ℝ}, s ∈ UnitI → t ∈ UnitI → ‖q s - q t‖ ≤ 16 * ‖s-t‖

theorem controlled (hq : Regular G q) (h : Small G q 4) : Controlled q := by
  have hi (i : Fin d) := interpolation (hq i) (G.degree i) (G.positive i)
    (fun j hj => h j (Nat.lt_succ_of_le (hj.trans (G.degree i))) i hj)
  constructor
  · intro s hs
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    obtain ⟨a,b,c,e,he,ha,hb,hc,hd⟩ := hi i
    rw [he]
    linarith [norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le ha
      (product_bound (unit_abs hs) hb)) (product_bound (bin_size hs) hc))
      (product_bound (tri_size hs) hd)]
  intro s t hs ht
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  obtain ⟨a,b,c,e,he,ha,hb,hc,hd⟩ := hi i
  have h' : (q s - q t) i = (s-t)*b + (bin s-bin t)*c + (tri s-tri t)*e := by
    simp only [Pi.sub_apply,he]; ring
  rw [h']
  have hst : ‖s-t‖ ≤ ‖s-t‖ := le_rfl
  linarith [norm_nonneg (s-t),norm_add_le_of_le (norm_add_le_of_le
    (product_bound hst hb) (product_bound (bin_diff hs ht) hc))
    (product_bound (tri_diff hs ht) hd)]

variable (G) (x : Vec (dim G))

lemma time_norm : ‖(read G x).t‖ ≤ ‖x‖ := norm_le_pi_norm x _

lemma value_norm (hs : s ∈ UnitI) : ‖(read G x).value s‖ ≤ 3 * ‖x‖ := by
  have ha : ‖(read G x).a‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => norm_le_pi_norm x _)
  have hb : ‖(read G x).b‖ ≤ ‖x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    by_cases h : 2 ≤ G.w i
    · simp only [read,dif_pos h]
      exact norm_le_pi_norm x _
    rw [(read G x).hb i (not_le.mp h),norm_zero]
    exact norm_nonneg _
  have hc : ‖(read G x).c‖ ≤ ‖x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    by_cases h : 3 ≤ G.w i
    · simp only [read,dif_pos h]
      exact norm_le_pi_norm x _
    rw [(read G x).hc i (not_le.mp h),norm_zero]
    exact norm_nonneg _
  have hs' {r : ℝ} {v : Vec d} (hr : ‖r‖ ≤ 1) (hv : ‖v‖ ≤ ‖x‖) :
      ‖r • v‖ ≤ ‖x‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hv
  unfold Jet.value
  linarith [norm_add_le_of_le (norm_add_le_of_le ha (hs' (unit_abs hs) hb))
    (hs' (bin_size hs) hc)]

#print axioms controlled
#print axioms value_norm
end Cyclic.Control.Period
