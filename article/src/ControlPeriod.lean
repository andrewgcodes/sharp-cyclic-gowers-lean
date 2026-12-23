import ControlPeriodTranslate
import ControlPeriodHeight
import GowersTransfer

/-!
# Quantitative degree-three suspension on the right quotient

The construction handles arbitrary integer translates and integer block
offsets. Its commutator height is unchanged. The last statement connects
the realization directly to the translated cutoff of finite transfer.
-/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false
variable {d N P M : ℕ} {G : Model d} {F : Vec d → ℂ} {B L : ℝ}

lemma dim_eq (G : Model d) : dim G = 1 + ∑ i, G.w i := by
  have he : ∑ i, G.w i = d + Fintype.card (Layer G 2) + Fintype.card (Layer G 3) := by
    have hd : d = (∑ _ : Fin d, 1 : ℕ) := by simp
    have hl (j : ℕ) : Fintype.card (Layer G j) = ∑ i, if j ≤ G.w i then 1 else 0 :=
      (Fintype.card_subtype _).trans (Finset.card_filter _ _)
    rw [hl,hl]
    conv => rhs; lhs; lhs; rw [hd]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := G.positive i
    have := G.degree i
    split_ifs <;> omega
  rw [dim,← Fintype.card_congr (Slot.proxyTypeEquiv G),he]
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega

lemma base_two (d : ℕ) (hM : 1 ≤ M) : 2 ≤ 1 + (d:ℝ) + M := by
  have : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  linarith [Nat.cast_nonneg (α := ℝ) d]

lemma ctrl_size (d : ℕ) (hM : 1 ≤ M) : 19 ≤ (1 + (d:ℝ) + M)^24 :=
  (by norm_num : (19:ℝ) ≤ 2^24).trans (pow_le_pow_left₀ (by norm_num) (base_two d hM) _)

lemma ctrl_cost (hM : 1 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L) (G : Model d) :
    (1+B+L)*((1+(d:ℝ)+M)^24)^13*((1+(dim G:ℝ)+M)^24)^13 ≤
      (1+B+L)*(1+(d:ℝ)+M)^1248 := by
  have hm := base_two d hM
  have he : (dim G : ℝ) ≤ 1+3*(d:ℝ) := by exact_mod_cast dim_bound G
  have hb : 1+(dim G:ℝ)+M ≤ (1+(d:ℝ)+M)^3 := by
    have hz : 4 ≤ (1+(d:ℝ)+M)^2 := (by norm_num : (4:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ (by norm_num) hm _)
    linarith [mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 1+(d:ℝ)+M),
      Nat.cast_nonneg (α := ℝ) M]
  calc
    _ ≤ (1+B+L)*((1+(d:ℝ)+M)^24)^13*(((1+(d:ℝ)+M)^3)^24)^13 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) hb _) _) (by positivity)
    _ = _ := by
      rw [mul_assoc (1+B+L),← pow_mul,← pow_mul,← pow_mul,← pow_add]

variable [NeZero N]

/-- General cutoff realization. The same group works for all translates. -/
theorem suspend {u : ℤ → Vec d} (hu : G.Curve u)
    (hM : 1 ≤ M) (hp : G.PresentationHeight M) (hF : G.Decoder 1 L F) (hL : 0 ≤ L)
    {ρ : ℝ → ℝ} (hρ : Cut B ρ) (t : ZMod N) (m : ℕ) :
    ∃ g F', (H G).Linear N g ∧
      (H G).Decoder 1 ((1+B+L)*(1+(d:ℝ)+M)^1248) F' ∧
      ∀ x : ZMod N, F' ((H G).orbit g x) =
        (ρ ((x-t).val/N) : ℂ) * F (u (↑(x-t).val + (m:ℤ))) := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨p,hp',he⟩ := regular_stretch hu N m
  obtain ⟨q,γ,hq,hsmall,hg,hi,hprod⟩ := hp'.reduce
  obtain ⟨h,hflow⟩ := flow_exists hg
  have hdr := readout_decoder (control_explicit d G M hM hp) (ctrl_size d hM)
    hF hL (controlled hq hsmall) hρ
  have hbig : 1 ≤ (1+B+L)*((1+(d:ℝ)+M)^24)^13 := by
    exact one_le_mul_of_one_le_of_one_le
      ((le_add_of_nonneg_right hρ.pos).trans (le_add_of_nonneg_right hL))
      (one_le_pow₀ (control_explicit d G M hM hp).one)
  have hnew := control_explicit _ (H G) M hM (presentation hM hp)
  obtain ⟨g,F',hg',hf',ht⟩ := translate hnew (ctrl_size _ hM) hdr hbig (hflow.linear hi) t
  refine ⟨g,F',hg',decoder_weaken hf' (ctrl_cost hM hρ.pos hL G),fun x => ?_⟩
  have hs : ((x-t).val:ℝ) / N ∈ Set.Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one hN).mpr (Nat.cast_lt.mpr (x-t).val_lt)⟩
  rw [ht,hflow.orbit,readout_flow hflow hi hF _ _ hs,hprod,he _ (↑(x-t).val + (m:ℤ))]
  rw [mul_div_cancel₀ _ hN.ne',Int.cast_add,Int.cast_natCast,Int.cast_natCast]

lemma circle_cut : Cut 1 (fun x => Gowers.circleCut ↑x) := by
  have hz : Gowers.circleCut ↑(0 : ℝ) = 0 := by
    by_contra h
    have hh := Gowers.circleCut_support (x := 0) (by constructor <;> norm_num)
      (subset_tsupport Gowers.circleCut h)
    exact (lt_irrefl 0) hh.1
  refine ⟨zero_le_one,fun {s} _ => ?_,fun {s t} _ _ => ?_,hz,?_⟩
  · rw [Real.norm_of_nonneg (Gowers.circleCut_nonneg _)]
    exact Gowers.circleCut_le _
  · have h := Gowers.circleCut_lipschitz.dist_le_mul ↑s ↑t
    rw [dist_eq_norm,dist_eq_norm,← AddCircle.coe_sub] at h
    rw [one_mul,Real.norm_eq_abs (s-t)]
    simp only [NNReal.coe_one,one_mul] at h
    apply h.trans
    rcases le_total |s-t| (|(1:ℝ)|/2) with he | he
    · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr he).le
    exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans he
  simpa only [AddCircle.coe_period,AddCircle.coe_zero] using hz

/-- Exact realization of the finite transfer test, without any rescaling. -/
theorem pull {p : ZMod P → Vec d} (hp : G.Polynomial p)
    (hM : 1 ≤ M) (hG : G.PresentationHeight M) (hF : G.Decoder 1 L F) (hL : 0 ≤ L)
    (t : ZMod N) (m : ℕ) :
    ∃ g F', (H G).Linear N g ∧
      (H G).Decoder 1 ((1+L)*(1+(d:ℝ)+M)^1249) F' ∧
      ∀ x : ZMod N, F' ((H G).orbit g x) = Gowers.pullTest t m (fun y => F (p y)) x := by
  obtain ⟨u,hu,he⟩ := hp.lift_zmod
  obtain ⟨g,F',hg,hf,ht⟩ := suspend hu hM hG hF hL circle_cut t (N*m)
  have hs : (1+1+L)*(1+(d:ℝ)+M)^1248 ≤ (1+L)*(1+(d:ℝ)+M)^1249 := by
    have he' : 1+1+L ≤ (1+L)*(1+(d:ℝ)+M) := by
      nlinarith [base_two d hM]
    refine (mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ (1+(d:ℝ)+M)^1248)).trans_eq ?_
    rw [mul_assoc,mul_comm (1+(d:ℝ)+M),← pow_succ]
  refine ⟨g,F',hg,decoder_weaken hf hs,fun x => ?_⟩
  rw [ht,hF.eq (he _)]
  simp only [Gowers.pullTest,Gowers.atBlock,Gowers.cutoff,Int.cast_add,Int.cast_natCast,
    Nat.cast_add]

#print axioms dim_eq
#print axioms suspend
#print axioms circle_cut
#print axioms pull
end Cyclic.Control.Period
