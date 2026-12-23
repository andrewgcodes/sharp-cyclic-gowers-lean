import CoordResolutionInverse

/-! Simultaneous dyadic separation on the compact quotient. -/
noncomputable section
namespace Cyclic.Coord.Resolution
set_option autoImplicit false
variable {d k : ℕ} {G : Model d} {M C R : ℝ} {x y : Vec d}

def atCopy (t : Fin k) : Model.Hom (U d k) (V d) where
  toFun g := pack (fun _ => read g t)
  mul g h := by apply ext_read; intro; simp
  level n g hg := by
    apply all_keys
    intro j s
    rw [pack_key,weight_U,read_get,← weight_U (t := t)]
    exact hg _
  lattice g hg := by
    apply (integer_iff _).mpr
    intro
    rw [read_pack]
    exact (integer_iff _).mp hg t

@[simp] lemma atCopy_read (t : Fin k) (g : Vec (dim d k)) (i : Fin 1) :
    read ((atCopy t).toFun g) i = read g t := read_pack (fun _ : Fin 1 => read g t) i

lemma atCopy_norm (t : Fin k) (g : Vec (dim d k)) : ‖(atCopy t).toFun g‖ ≤ ‖g‖ := by
  apply (small_iff _ (norm_nonneg g)).mpr
  intro i
  rw [atCopy_read]
  exact (small_iff _ (norm_nonneg g)).mp le_rfl t

def double (d : ℕ) : Model.Hom (V d) (V d) where
  toFun g := pack (fun i => (read g i).twice)
  mul g h := by apply ext_read; intro; simp [Block.twice_op]
  level n g hg := by
    apply all_keys
    intro i s
    rw [pack_key,weight_U]
    have hf : (read g i).Filtered n := by
      intro u
      rw [read_get,← weight_U (t := i)]
      exact hg _
    exact hf.twice s
  lattice g hg := by
    apply (integer_iff _).mpr
    intro i
    rw [read_pack]
    exact ((integer_iff _).mp hg i).twice

@[simp] lemma double_read (g : Vec (vdim d)) (i : Fin 1) :
    read ((double d).toFun g) i = (read g i).twice :=
  read_pack (fun j : Fin 1 => (read g j).twice) i

lemma double_norm (g : Vec (vdim d)) :
    2 * ‖g‖ ≤ ‖(double d).toFun g‖ ∧ ‖(double d).toFun g‖ ≤ 8 * ‖g‖ := by
  constructor
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply (small_iff _ (by positivity)).mpr
    intro i
    have h := (small_iff ((double d).toFun g) (norm_nonneg _)).mp le_rfl i
    rw [double_read] at h
    exact h.half (norm_nonneg _)
  · apply (small_iff _ (by positivity)).mpr
    intro i
    rw [double_read]
    exact ((small_iff _ (norm_nonneg g)).mp le_rfl i).twice (norm_nonneg _)

def layer (G : Model d) (k : ℕ) (t : Fin (k+1)) (x : Vec d) :=
  (atCopy t).toFun ((theta G (k+1)).toFun x)

lemma layer_zero (G : Model d) (k : ℕ) (x : Vec d) : layer G k 0 x = (ι G).toFun x := by
  apply ext_read
  intro i
  rw [layer,atCopy_read,theta_read,read_iota]
  rfl

lemma layer_next (G : Model d) (t u : Fin (k+1)) (he : u.val = t.val + 1) (x : Vec d) :
    (double d).toFun (layer G k t x) = layer G k u x := by
  apply ext_read
  intro i
  simp only [layer,double_read,atCopy_read,theta_read,he,Block.iter]

def sep (G : Model d) (k : ℕ) (x y : Vec d) :=
  (U d (k+1)).dist ((theta G (k+1)).toFun x) ((theta G (k+1)).toFun y)

lemma sep_nonneg (G : Model d) (k : ℕ) (x y : Vec d) : 0 ≤ sep G k x y :=
  Model.dist_nonneg _ _ _

lemma layer_le (t : Fin (k+1)) (x y : Vec d) :
    (V d).dist (layer G k t x) (layer G k t y) ≤ sep G k x y :=
  (atCopy t).contraction (atCopy_norm t) _ _

lemma dyadic (hV : (V d).Control C) (hs : 9*C^8*sep G k x y < 1) :
    ∃ a, (V d).EquivMod ((V d).mul a ((ι G).toFun x)) ((ι G).toFun y) ∧
      2^k * ‖a‖ ≤ C^4 * sep G k x y := by
  let ε := sep G k x y
  have hε : 0 ≤ ε := sep_nonneg _ _ _ _
  have hc := hV.pos
  have hc4 : C^4 * ε < 1 := by
    have h : C^4 ≤ 9 * C^8 := by
      have h' := pow_le_pow_right₀ hV.one (by decide : 4 ≤ 8)
      linarith [show 0 ≤ C^8 by positivity]
    exact (mul_le_mul_of_nonneg_right h hε).trans_lt hs
  have h (t : Fin (k+1)) :
      ∃ a, (V d).EquivMod ((V d).mul a (layer G k t x)) (layer G k t y) ∧ ‖a‖ ≤ C^4 * ε := by
    have ht := mul_le_mul_of_nonneg_left (layer_le (G := G) t x y) (by positivity : 0 ≤ C^4)
    obtain ⟨a,ha,hle⟩ := hV.steps.displacement (ht.trans_lt hc4)
    exact ⟨a,ha,hle.trans ht⟩
  choose a ha hb using h
  have next (t u : Fin (k+1)) (e : u.val = t.val + 1) : 2 * ‖a t‖ ≤ ‖a u‖ := by
    have hh := (double d).equiv (ha t)
    rw [(double d).mul,layer_next _ t u e,layer_next _ t u e] at hh
    have hbound : C^4 * (‖(double d).toFun (a t)‖ + ‖a u‖) < 1 := by
      calc
        _ ≤ C^4 * (8 * (C^4 * ε) + C^4 * ε) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add ((double_norm (a t)).2.trans (mul_le_mul_of_nonneg_left (hb t)
              (by norm_num))) (hb u)) (by positivity)
        _ = 9 * C^8 * ε := by ring
        _ < 1 := hs
    exact (double_norm (a t)).1.trans_eq (congrArg norm (hV.unique hh (ha u) hbound))
  have hpow (n : ℕ) (hn : n ≤ k) : 2^n * ‖a 0‖ ≤ ‖a ⟨n,hn.trans_lt k.lt_succ_self⟩‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans (next _ _ rfl)
  refine ⟨a 0,?_,(hpow k le_rfl).trans (hb _)⟩
  simpa only [layer_zero] using ha 0

theorem separate (hG : G.Control M) (hV : (V d).Control C) (hR : 1 ≤ R)
    (hbits : cost M C * R * C^4 ≤ 2^k) (x y : Vec d) :
    1 ≤ 9*C^8*sep G k x y ∨ R * G.dist x y ≤ sep G k x y := by
  by_cases hs : 1 ≤ 9*C^8*sep G k x y
  · exact Or.inl hs
  right
  obtain ⟨a,ha,hle⟩ := dyadic hV (lt_of_not_ge hs)
  have hc := hV.pos
  have hp := cost_one hG.one hV.one
  have hr := zero_lt_one.trans_le hR
  have he : cost M C * R * ‖a‖ ≤ sep G k x y := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < C^4)
    rw [← mul_assoc,mul_comm (C^4)]
    exact (mul_le_mul_of_nonneg_right hbits (norm_nonneg _)).trans hle
  have hs' : cost M C * ‖a‖ < 1 := by
    have h : 1 ≤ 9 * C^8 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hV.one)
    have h' := (le_mul_of_one_le_left (sep_nonneg G k x y) h).trans_lt (lt_of_not_ge hs)
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith : 0 ≤ cost M C) hR)
      (norm_nonneg _)).trans_lt (he.trans_lt h')
  exact (mul_le_mul_of_nonneg_left (local_inverse hG hV ha hs') hr.le).trans
    ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le hp) (norm_nonneg _)).trans he)

lemma transfer (hG : G.Control M) (hV : (V d).Control C) (hR : 1 ≤ R)
    (hbits : cost M C * R * C^4 ≤ 2^k) {F : Vec d → ℂ} (hF : G.Decoder 1 R F) :
    ∃ H, (U d (k+1)).Decoder 1 (Real.sqrt 2 * (18*C^8)) H ∧
      ∀ x, H ((theta G (k+1)).toFun x) = F x := by
  have hc := hV.pos
  apply (U d (k+1)).extend_decoder _ _ (by positivity) hF.1
  intro x y
  change _ ≤ 18*C^8*sep G k x y
  rcases separate hG hV hR hbits x y with hs|hs
  · apply (norm_sub_le _ _).trans
    linarith [hF.1 x,hF.1 y]
  exact (hF.2 x y).trans (hs.trans (le_mul_of_one_le_left (sep_nonneg _ _ _ _)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hV.one))))

#print axioms dyadic
#print axioms separate
#print axioms transfer
end Cyclic.Coord.Resolution
