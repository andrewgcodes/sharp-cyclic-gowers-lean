import OrdersUnitsNearFourReadSmall

/-! Small representatives in the quotient by short periods.
If two representatives are sufficiently close they coincide modulo W. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Slope
set_option autoImplicit false
variable {r : ℕ} {U : Vec r} {W : Submodule ℝ (Vec r)} {R D : ℝ}
  {x y : Vec r} {a b : Y r}

def Rep (U : Vec r) (W : Submodule ℝ (Vec r)) (x : Vec r) (a : Y r) : Prop :=
  read U x = a.1 ∧ ∃ w ∈ W, Coord.integral (x + w - a.2)

lemma Rep.sub (hx : Rep U W x a) (hy : Rep U W y b) : Rep U W (x-y) (a-b) := by
  obtain ⟨h,w,hw,hi⟩ := hx
  obtain ⟨k,v,hv,hj⟩ := hy
  refine ⟨by rw [map_sub,h,k]; rfl,w-v,W.sub_mem hw hv,?_⟩
  convert hi.sub hj using 1
  rw [Prod.snd_sub]
  abel

lemma Rep.neg (hx : Rep U W x a) : Rep U W (-x) (-a) := by
  have h0 : Rep U W 0 0 := ⟨map_zero _,0,W.zero_mem,by simp⟩
  simpa only [zero_sub] using h0.sub hx

lemma Rep.add (hx : Rep U W x a) (hy : Rep U W y b) : Rep U W (x+y) (a+b) := by
  simpa only [sub_neg_eq_add] using hx.sub hy.neg

lemma Rep.zsmul (hx : Rep U W x a) (n : ℤ) : Rep U W (n • x) (n • a) := by
  obtain ⟨h,w,hw,hi⟩ := hx
  refine ⟨by rw [map_zsmul,h];rfl,n • w,?_,?_⟩
  · rw [← Int.cast_smul_eq_zsmul ℝ]
    exact W.smul_mem _ hw
  change Coord.integral (n • x + n • w - n • a.2)
  rw [← smul_add,← smul_sub]
  intro i
  obtain ⟨u,hu⟩ := hi i
  exact ⟨n*u,by rw [Pi.smul_apply,hu,zsmul_eq_mul,Int.cast_mul]⟩

lemma Rep.nsmul (hx : Rep U W x a) (n : ℕ) : Rep U W (n • x) (n • a) := by
  simpa only [natCast_zsmul] using hx.zsmul n

lemma Rep.mem (h : Gap U W R) (hx : Rep U W x 0) (hd : ‖x‖ ≤ R) : x ∈ W := by
  obtain ⟨he,w,hw,hi⟩ := hx
  have hp : Period U (x+w) := by
    refine ⟨by rw [map_add,h.zero w hw,add_zero]; exact he,?_⟩
    simpa only [Prod.snd_zero,sub_zero] using hi
  have ht := h.far _ hp w hw (by rwa [add_sub_cancel_right])
  simpa only [add_sub_cancel_right] using W.sub_mem ht hw

lemma Rep.change (h : Gap U W R) (hx : Rep U W x a) (he : x-y ∈ W) :
    Rep U W y a := by
  obtain ⟨hf,w,hw,hi⟩ := hx
  have hz := h.zero _ he
  rw [map_sub,hf] at hz
  refine ⟨(sub_eq_zero.mp hz).symm,x-y+w,W.add_mem he hw,?_⟩
  convert hi using 1
  abel

theorem divided {M : ℕ} (hM : 1 ≤ M) (h : Gap U W R) (hR : 3*D ≤ R)
    (hs : ∀ i : ℕ, i ≤ M → Small U W D (i • a)) :
    Small U W (D/M) a := by
  choose z hz hr hi using hs
  have hz' (i : ℕ) (h : i ≤ M) : Rep U W (z i h) (i • a) := ⟨hr i h,hi i h⟩
  have he (i : ℕ) (hle : i ≤ M) : z i hle - i • z 1 hM ∈ W := by
    induction i with
    | zero =>
      rw [zero_smul,sub_zero]
      apply Rep.mem h
      · simpa only [zero_smul] using hz' 0 hle
      · linarith [hz 0 hle,norm_nonneg (z 0 hle)]
    | succ i ih =>
      have hp : i ≤ M := by omega
      have hrep := (hz' (i+1) hle).sub ((hz' i hp).add (hz' 1 hM))
      rw [one_smul,succ_nsmul,sub_self] at hrep
      have hm := Rep.mem h hrep (by
        apply (norm_sub_le _ _).trans
        linarith [hz (i+1) hle,hz i hp,hz 1 hM,norm_add_le (z i hp) (z 1 hM)])
      convert W.add_mem hm (ih hp) using 1
      rw [succ_nsmul]
      abel
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hh := W.smul_mem ((M:ℝ)⁻¹) (he M le_rfl)
  rw [smul_sub,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp.ne'] at hh
  have heq : z 1 hM - (M:ℝ)⁻¹ • z M le_rfl ∈ W := by
    simpa using W.neg_mem hh
  have h1 := hz' 1 hM
  rw [one_smul] at h1
  refine ⟨_,?_,Rep.change h h1 heq⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hz M le_rfl) (inv_nonneg.mpr hp.le)

#print axioms divided
end Cyclic.Orders.NearFour.Slope
end
