import OrdersControlQuantRaw

/-! Absorbing fixed degree constants and fixed powers into bit bounds. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period.Quant
set_option autoImplicit false
variable {B b c d k : ℕ} {G : Model d} {C : ℝ}

def cap (B a : ℕ) : ℝ := 2^(B^a)

lemma cap_two (hB : 2 ≤ B) (a : ℕ) : 2 ≤ cap B a := by
  unfold cap
  exact le_self_pow₀ (by norm_num) (by positivity)

lemma cap_mono (hB : 2 ≤ B) (h : b ≤ c) : cap B b ≤ cap B c :=
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by omega) h)

lemma bits_le_cap (_hB : 2 ≤ B) (hb : 1 ≤ b) : (2:ℝ)^B ≤ cap B b :=
  pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow (by omega) _)

lemma degree_le (hB : 2 ≤ B) (c : ℕ) : c ≤ B^c :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hB c)

lemma absorb_pow (hB : 2 ≤ B) (b c : ℕ) : (cap B b)^c ≤ cap B (b+c) := by
  unfold cap
  rw [← pow_mul,pow_add B]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (degree_le hB c))

theorem seed (k : ℕ) (C : ℝ) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ B : ℕ, 2 ≤ B → 1+k*B ≤ B^b ∧ C ≤ cap B b := by
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine ⟨k+1+1+n,by omega,fun B hB => ⟨?_,?_⟩⟩
  · calc
      1+k*B ≤ (k+1)*B := by rw [Nat.add_mul,one_mul];omega
      _ ≤ B^(k+1)*B := Nat.mul_le_mul_right _ (degree_le hB _)
      _ ≤ _ := by rw [← pow_succ];exact Nat.pow_le_pow_right (by omega) (by omega)
  refine hn.le.trans ?_
  unfold cap
  exact_mod_cast (show n ≤ 2^(B^(k+1+1+n)) from
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      ((show n ≤ k+1+1+n by omega).trans (degree_le hB _))))

def RawTransfer (k : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B → ∀ R : Raw d, R.step = k →
    (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖R.mul x y‖ ≤ (2:ℝ)^B) →
      R.model.ChartBound ((2:ℝ)^(B^C))

theorem prepare (k : ℕ) (hk : 1 ≤ k) (ht : RawTransfer k) :
    ∃ (a : ℕ) (C : ℝ), 1 ≤ a ∧ CurveBound k C ∧ ∀ {d B : ℕ}, 2 ≤ B → d ≤ B →
      ∀ G : Model d, G.step = k → G.ChartBound ((2:ℝ)^B) →
        C ≤ cap B a ∧ (dim G:ℝ) ≤ cap B a ∧ (H G).ChartBound (cap B a) := by
  obtain ⟨C,hC⟩ := curve_bound k
  obtain ⟨b,hb,hs⟩ := seed k C
  obtain ⟨c,hc,hc'⟩ := ht
  let e := b + (k+(1+(k+1)))
  refine ⟨e*c,C,by unfold e;exact Nat.mul_pos (by omega) hc,hC,?_⟩
  intro d B hB hd G hg hG
  have hbe : b ≤ e := Nat.le_add_right _ _
  have he : e ≤ e*c := Nat.le_mul_of_pos_right _ hc
  obtain ⟨hsize,hcap⟩ := hs B hB
  have hdim : dim G ≤ B^e := by
    have h := dim_bound G
    rw [hg] at h
    exact h.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _).trans
      (hsize.trans (Nat.pow_le_pow_right (by omega) hbe)))
  refine ⟨hcap.trans (cap_mono hB (hbe.trans he)),?_,?_⟩
  · apply le_trans _ (cap_mono hB he)
    unfold cap
    exact_mod_cast (hdim.trans (Nat.lt_two_pow_self.le))
  have hb' : 2 ≤ B^e := hB.trans (Nat.le_self_pow (by omega) _)
  unfold cap
  rw [pow_mul B]
  apply hc' hb' hdim (raw G) (by change max 1 G.step = k;omega)
  intro x y hx hy
  have hC' : CurveBound G.step C := hg.symm ▸ hC
  have h := raw_growth hC' hcap (cap_two hB b) (hG.mono (bits_le_cap hB hb)) hx hy
  rw [hg] at h
  exact h.trans (absorb_pow hB b _)

#print axioms prepare
end Cyclic.Orders.Nil.Period.Quant
