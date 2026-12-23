import OrdersPaper
import OrdersLowerExact
import IntervalU4Defs

/-! Interval inverse theorems for all orders. The interval is [0,N), indexed
by least representatives. Its relative norm uses zero extension to C_(8N).
The two conclusions below may use different nilsequences. -/
noncomputable section
namespace Cyclic.Orders
open scoped NNReal BigOperators ComplexConjugate
set_option autoImplicit false

theorem normalized_interval (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Interval.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^C ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^(8*N) ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < 8*N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, G.PaperLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ := by
  obtain ⟨C,hC,H⟩ := normalized_paper s hs
  let D := C*4^C + 4*C
  have hD : 4*C ≤ D := Nat.le_add_left _ _
  refine ⟨D,by omega,?_⟩
  intro N _ δ hδ hu f hf h4
  obtain ⟨d,hd,G,hstep,hG,hP,g,hg,hm,F,L,hl,hb,hc⟩ :=
    H (8*N) (δ/8) (by positivity) _ (Interval.extend_bound hf) (Interval.lower hδ h4)
  refine ⟨d,?_,G,hstep,hG,hP,g,hg,hm,F,L,hl,hb,?_⟩
  · obtain ⟨h1,hlog⟩ := Interval.log_bound hδ hu
    have h' : (C:ℝ) * 4^C ≤ D := by exact_mod_cast (Nat.le_add_right (C*4^C) (4*C))
    have h2 := (Interval.log_bound (δ := δ/8) (by positivity) (by linarith)).1
    refine hd.trans ?_
    calc
      _ ≤ C * (4 * Real.logb 2 (2/δ))^C := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans h2) hlog _) (Nat.cast_nonneg _)
      _ = ((C:ℝ)*4^C) * Real.logb 2 (2/δ)^C := by rw [mul_pow,← mul_assoc]
      _ ≤ _ := mul_le_mul h' (pow_le_pow_right₀ h1 (by omega))
        (pow_nonneg (zero_le_one.trans h1) _) (Nat.cast_nonneg _)
  have he := Interval.extend_corr f (fun x => F (QuotientGroup.mk (g ^ x.val)))
  have hv (x : ZMod N) : (x.val : ZMod (8*N)).val = x.val :=
    ZMod.val_natCast_of_lt (by have := x.val_lt; omega)
  simp only [hv] at he
  exact (pow_le_pow_of_le_one (by positivity) (by linarith : δ/2 ≤ 1) hD).trans
    ((Interval.loss_bound hδ hu C).trans (hc.trans he))

theorem optimal_interval (s : ℕ) (hs : 2 ≤ s) :
    ∃ (C : ℕ) (B : ℝ → ℝ), 1 ≤ C ∧ (∀ δ, 1 ≤ B δ) ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Interval.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^(8*N) ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < 8*N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, (L:ℝ) ≤ B δ ∧
          (∀ x, ‖F x‖ ≤ 1) ∧ G.PaperLipschitz L F ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ := by
  obtain ⟨C,B,hC,hB,H⟩ := optimal_paper s hs
  let D := C*4^(s-2) + 4*C
  have hD : 4*C ≤ D := Nat.le_add_left _ _
  refine ⟨D,fun δ => B (δ/8),by omega,fun δ => hB (δ/8),?_⟩
  intro N _ δ hδ hu f hf h4
  obtain ⟨d,hd,G,hstep,hG,hP,g,hg,hm,F,L,hL,hb,hl,hc⟩ :=
    H (8*N) (δ/8) (by positivity) _ (Interval.extend_bound hf) (Interval.lower hδ h4)
  refine ⟨d,?_,G,hstep,hG,hP,g,hg,hm,F,L,hL,hb,hl,?_⟩
  · obtain ⟨h1,hlog⟩ := Interval.log_bound hδ hu
    have h' : (C:ℝ) * 4^(s-2) ≤ D := by exact_mod_cast (Nat.le_add_right (C*4^(s-2)) (4*C))
    have h2 := (Interval.log_bound (δ := δ/8) (by positivity) (by linarith)).1
    refine hd.trans ?_
    calc
      _ ≤ C * (4 * Real.logb 2 (2/δ))^(s-2) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans h2) hlog _) (Nat.cast_nonneg _)
      _ = ((C:ℝ)*4^(s-2)) * Real.logb 2 (2/δ)^(s-2) := by rw [mul_pow,← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right h' (pow_nonneg (zero_le_one.trans h1) _)
  have he := Interval.extend_corr f (fun x => F (QuotientGroup.mk (g ^ x.val)))
  have hv (x : ZMod N) : (x.val : ZMod (8*N)).val = x.val :=
    ZMod.val_natCast_of_lt (by have := x.val_lt; omega)
  simp only [hv] at he
  exact (pow_le_pow_of_le_one (by positivity) (by linarith : δ/2 ≤ 1) hD).trans
    ((Interval.loss_bound hδ hu C).trans (hc.trans he))

#print axioms normalized_interval
#print axioms optimal_interval

open Gowers Finset

private theorem quotient_mean {H K : Type} [AddCommGroup H] [Fintype H]
    [AddCommGroup K] [Fintype K] (q : H →+ K) (hq : Function.Surjective q) (f : K → ℂ) :
    (𝔼 x, f (q x)) = 𝔼 y, f y := by
  calc
    _ = 𝔼 _ : K, (𝔼 x, f (q x)) := (Fintype.expect_const _).symm
    _ = 𝔼 y, 𝔼 x, f (y + q x) := by
      refine expect_congr rfl fun y _ => ?_
      obtain ⟨z,rfl⟩ := hq y
      simpa only [map_add] using (expect_translate z (fun x => f (q x))).symm
    _ = _ := by
      rw [expect_comm]
      simp_rw [show ∀ x y, f (y + q x) = f (q x + y) by intros; rw [add_comm],
        expect_translate,Fintype.expect_const]

private theorem quotient_U {H K : Type} [AddCommGroup H] [Fintype H]
    [AddCommGroup K] [Fintype K] (q : H →+ K) (hq : Function.Surjective q) (s : ℕ) (f : K → ℂ) :
    U s (fun x => f (q x)) = U s f := by
  let Q : (Fin s → H) →+ (Fin s → K) :=
    { toFun := fun h i => q (h i)
      map_zero' := by funext i; exact map_zero q
      map_add' := by intro a b; funext i; exact map_add q (a i) (b i) }
  have hQ : Function.Surjective Q := by
    intro k
    choose h hh using fun i => hq (k i)
    exact ⟨h,funext hh⟩
  have hmix : mixed (fun _ : Finset (Fin s) => fun x => f (q x)) =
      mixed (fun _ : Finset (Fin s) => f) := by
    unfold mixed
    rw [← quotient_mean Q hQ (fun h => 𝔼 x, cube (fun _ => f) h x)]
    refine expect_congr rfl fun h _ => ?_
    rw [← quotient_mean q hq (fun x => cube (fun _ => f) (Q h) x)]
    simp only [cube,vertex,map_add,map_sum]
    rfl
  unfold U
  rw [hmix]

theorem cyclic_le_interval {N : ℕ} [NeZero N] (s : ℕ) (f : ZMod N → ℂ) :
    U s f ≤ 8 * Interval.U s f := by
  let q := ZMod.castHom (show N ∣ 8*N from dvd_mul_left _ _) (ZMod N)
  have hq : Function.Surjective q.toAddMonoidHom := ZMod.castHom_surjective (show N ∣ 8*N from dvd_mul_left _ _)
  let t : Fin 8 → ZMod (8*N) := fun i => -((N*i.val : ℕ) : ZMod (8*N))
  have hN := NeZero.pos N
  have decomp : (fun x => f (q.toAddMonoidHom x)) =
      fun x => ∑ i, Interval.extend f (t i + x) := by
    funext x
    let j : Fin 8 := ⟨x.val / N, (Nat.div_lt_iff_lt_mul hN).2 x.val_lt⟩
    have hval (i : Fin 8) (h : (t i+x).val < N) :
        x.val = (t i+x).val + N*i.val := by
      have heq : x = (↑((t i+x).val + N*i.val) : ZMod (8*N)) := by
        rw [Nat.cast_add,ZMod.natCast_zmod_val]
        dsimp [t]
        abel
      have hle : (t i+x).val + N*i.val < 8*N := by
        calc
          _ < N*(i.val+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
          _ ≤ 8*N := by rw [mul_comm 8 N]; exact Nat.mul_le_mul_left _ i.isLt
      exact (congrArg ZMod.val heq).trans (ZMod.val_natCast_of_lt hle)
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · have hj : t j+x = (↑(x.val % N) : ZMod (8*N)) := by
        have e : (↑(x.val % N) : ZMod (8*N)) + ((N*j.val : ℕ) : ZMod (8*N)) = x := by
          dsimp only [j]
          rw [← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
        dsimp only [t]
        exact (congrArg (fun z => -((N*j.val : ℕ) : ZMod (8*N)) + z) e.symm).trans (by abel)
      have hrem := Nat.mod_lt x.val hN
      have hqv : q.toAddMonoidHom x = (x.val : ZMod N) := by
        exact (congrArg q (ZMod.natCast_zmod_val x)).symm.trans (map_natCast q _)
      rw [hj,Interval.extend,ZMod.val_natCast_of_lt (by omega),if_pos hrem,hqv,
        ← ZMod.val_natCast N x.val,ZMod.natCast_zmod_val]
    · intro i _ hij
      rw [Interval.extend, if_neg]
      intro h
      apply hij
      apply Fin.ext
      change i.val = x.val / N
      rw [hval i h, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt h, zero_add]
  have hmul := U_sum s (fun i : Fin 8 => fun x => Interval.extend f (t i + x))
  rw [← quotient_U q.toAddMonoidHom hq s f, decomp]
  apply hmul.trans
  simp only [U_translate,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hd := Interval.denominator (N := N) s
  have hle : U s (Interval.extend (fun _ : ZMod N => 1)) ≤ 1 :=
    U_one_bound _ (Interval.extend_bound (fun _ => by simp))
  exact (le_div_iff₀ ((by norm_num : (0:ℝ) < 1/8).trans_le hd)).mpr
    (mul_le_of_le_one_right (U_nonneg _ _) hle)

namespace Nil.Lower
theorem exact_interval_family (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ f : Family, (∀ p [NeZero p], ∀ x, ‖f p x‖ = 1) ∧
      (∀ p [NeZero p], (1/4:ℝ)^(m*r) / 8 ≤ Interval.U (m+2) (f p)) ∧
      ∀ (k M : ℕ) (L : ℝ≥0) (ε : ℝ), 0 < ε →
        ∃ P : ℕ, ∀ p [NeZero p], Nat.Prime p → P ≤ p →
          ∀ d, d < m*r + (r+1)^m → ∀ G : Model d, G.step ≤ k →
          (G.Rationality M ∨ G.PresentationHeight M) →
          ∀ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) → (LipschitzWith L F ∨ G.WordLipschitz L F) →
          (∀ g : ℤ → Vec d, G.Curve g →
            ‖𝔼 x, f p x * conj (F (G.project (g x.val)))‖ ≤ ε) ∧
          (∀ g : ZMod p → Vec d, G.Polynomial g →
            ‖𝔼 x, f p x * conj (F (G.project (g x)))‖ ≤ ε) := by
  obtain ⟨f,hf,hn,hc⟩ := exact_family m r hm hr
  refine ⟨f,hf,?_,hc⟩
  intro p _
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
    ((hn p).trans (by rw [mul_comm]; exact cyclic_le_interval _ _))

end Nil.Lower

#print axioms cyclic_le_interval
#print axioms Nil.Lower.exact_interval_family

namespace Goal
open Nil

def IntervalBudget (H : Height) (s : ℕ) (δ D : ℝ) (k M : ℕ) (L : ℝ≥0) (η : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) → δ ≤ Interval.U s f →
    ∃ d : ℕ, (d:ℝ) ≤ D ∧ ∃ G : Model d, G.step ≤ k ∧ H G M ∧
      ∃ g : ℤ → Vec d, G.Curve g ∧ ∃ F : G.Space → ℂ, (∀ x, ‖F x‖ ≤ 1) ∧
        (LipschitzWith L F ∨ G.WordLipschitz L F) ∧
        η ≤ ‖𝔼 x, f x * conj (F (G.project (g x.val)))‖

def IntervalAttainable (H : Height) (s : ℕ) (e : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ (k M : ℕ) (L : ℝ≥0) (η : ℝ), 0 < η ∧ IntervalBudget H s δ (C*Real.logb 2 (2/δ)^e) k M L η


private theorem rpow_shift {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (e : ℝ) :
    Real.logb 2 (2/(δ/8))^e ≤ (4:ℝ)^|e| * Real.logb 2 (2/δ)^e := by
  obtain ⟨h1,h4⟩ := Interval.log_bound hδ hu
  have hp : 0 < Real.logb 2 (2/δ) := by linarith
  have hlo : Real.logb 2 (2/δ) ≤ Real.logb 2 (2/(δ/8)) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  rcases le_total 0 e with he|he
  · rw [abs_of_nonneg he,← Real.mul_rpow (by norm_num) hp.le]
    exact Real.rpow_le_rpow (hp.le.trans hlo) h4 he
  · exact (Real.rpow_le_rpow_of_nonpos hp hlo he).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (abs_nonneg e)))

theorem interval_iff_curve {H : Height} {s : ℕ} {e : ℝ} :
    IntervalAttainable H s e ↔ CurveAttainable H s e := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C * 4^|e|,one_le_mul_of_one_le_of_one_le hC
      (Real.one_le_rpow (by norm_num) (abs_nonneg e)),?_⟩
    intro δ hδ hu
    obtain ⟨k,M,L,η,hη,hb⟩ := h (δ/8) (by positivity) (by linarith)
    refine ⟨k,M,L,η,hη,?_⟩
    intro N _ f hf hn
    have hi : δ/8 ≤ Interval.U s f :=
      (div_le_iff₀ (by norm_num : (0:ℝ) < 8)).mpr
        (hn.trans (by rw [mul_comm]; exact cyclic_le_interval s f))
    obtain ⟨d,hd,w⟩ := hb N f hf hi
    rw [mul_assoc]
    exact ⟨d,hd.trans (mul_le_mul_of_nonneg_left (rpow_shift hδ hu e) (by linarith)),w⟩
  · rintro ⟨C,hC,h⟩
    refine ⟨C * 4^|e|,one_le_mul_of_one_le_of_one_le hC
      (Real.one_le_rpow (by norm_num) (abs_nonneg e)),?_⟩
    intro δ hδ hu
    obtain ⟨k,M,L,η,hη,hb⟩ := h (δ/8) (by positivity) (by linarith)
    refine ⟨k,M,L,η,hη,?_⟩
    intro N _ f hf hn
    obtain ⟨d,hd,G,hk,hG,g,hg,F,hf',hl,hc⟩ :=
      hb (8*N) _ (Interval.extend_bound hf) (Interval.lower hδ hn)
    rw [mul_assoc]
    refine ⟨d,hd.trans (mul_le_mul_of_nonneg_left (rpow_shift hδ hu e) (by linarith)),
      G,hk,hG,g,hg,F,hf',hl,?_⟩
    have he := Interval.extend_corr f (fun x => conj (F (G.project (g x.val))))
    have hv (x : ZMod N) : (x.val : ZMod (8*N)).val = x.val :=
      ZMod.val_natCast_of_lt (by have := x.val_lt; omega)
    simp only [hv] at he
    exact hc.trans he

end Goal

theorem minimum_interval_exponent (s : ℕ) (hs : 2 ≤ s) :
    IsLeast {e : ℝ | Goal.IntervalAttainable Goal.EitherHeight s e} ((s-2:ℕ):ℝ) := by
  simp only [Goal.interval_iff_curve]
  exact minimum_segment_exponent s hs

#print axioms Goal.interval_iff_curve
#print axioms minimum_interval_exponent

/-- Conditional transfer of both guarantees for a single test. -/
theorem interval_of_combined (s : ℕ) (h : Goal.Combined s) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Interval.U s f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(s-2) ∧
        ∃ G : Nil.Model d, G.step = s-1 ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^(8*N) ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < 8*N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, G.PaperLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ := by
  obtain ⟨C,_,hC,_,H⟩ := h
  let D := C*4^(s-2) + 4*C
  have hD : 4*C ≤ D := Nat.le_add_left _ _
  refine ⟨D,by omega,?_⟩
  intro N _ δ hδ hu f hf h4
  obtain ⟨d,hd,G,hstep,hG,g,hg,hm,F,L,_,_,hl,_,hb,hc⟩ :=
    H (8*N) (δ/8) (by positivity) _ (Interval.extend_bound hf) (Interval.lower hδ h4)
  refine ⟨d,?_,G,hstep,hG,G.paper_presentation hG,g,hg,hm rfl,fun x => conj (F x),L,
    G.conjugate hl,fun x => by rw [Complex.norm_conj]; exact hb rfl x,?_⟩
  · obtain ⟨h1,hlog⟩ := Interval.log_bound hδ hu
    have h' : (C:ℝ) * 4^(s-2) ≤ D := by exact_mod_cast (Nat.le_add_right (C*4^(s-2)) (4*C))
    have h2 := (Interval.log_bound (δ := δ/8) (by positivity) (by linarith)).1
    refine hd.trans ?_
    calc
      _ ≤ C * (4 * Real.logb 2 (2/δ))^(s-2) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans h2) hlog _) (Nat.cast_nonneg _)
      _ = ((C:ℝ)*4^(s-2)) * Real.logb 2 (2/δ)^(s-2) := by rw [mul_pow,← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right h' (pow_nonneg (zero_le_one.trans h1) _)
  have he := Interval.extend_corr f (fun x => conj (F (QuotientGroup.mk (g ^ x.val))))
  have hv (x : ZMod N) : (x.val : ZMod (8*N)).val = x.val :=
    ZMod.val_natCast_of_lt (by have := x.val_lt; omega)
  simp only [hv] at he
  exact (pow_le_pow_of_le_one (by positivity) (by linarith : δ/2 ≤ 1) hD).trans
    ((Interval.loss_bound hδ hu C).trans (hc.trans he))

#print axioms interval_of_combined

end Cyclic.Orders
end
