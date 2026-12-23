import OrdersGowersNearFourVertical

/-! Extract a Freiman restriction without reselecting a single
frequency. The one-variable input can be any surviving line. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Spectrum
open Finset Sharp U3.Analytic
open Cube (pr points len)
open scoped Classical Pointwise
set_option autoImplicit false
variable {p n : ℕ} [NeZero p]

private lemma growth (K a b c : ℝ) (ha : a ≤ 8 * 2^n * b)
    (hb : c ≤ 8388608 * ((2:ℝ)^n)^9 * a) (hK : K = 2^(26+n*10)) :
    c ≤ K * b := by
  apply hb.trans
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq ?_
  rw [hK,pow_add,pow_mul]
  ring

theorem line (hn : 1 ≤ n) {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (E : ZMod p → Prop) (ξ : ZMod p → ZMod p)
    (he : eps n ≤ pr E) (hm : ∀ x, E x → eps n ≤ mass f x (ξ x)) :
    ∃ D : ZMod p → Prop, (∀ x, D x → E x) ∧ eps (600*n) ≤ pr D ∧
      Freiman D (fun x => ((ξ x).val:ℝ)/p) := by
  let A := univ.filter E
  let S := points (vertical ξ) A
  have hs : S.card = A.card := points_card _ _
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
  have ha : eps n * (p:ℝ) ≤ A.card := by
    rw [Cube.le_pr,Counting.size,ZMod.card] at he
    exact he
  have hpos : (0:ℝ) < S.card := by
    rw [hs]
    exact (mul_pos (eps_pos _) hp).trans_le ha
  have he' : (S.card:ℝ)^3 / 2^(n*8+1) ≤ (S.addEnergy S:ℝ) := by
    have hi := graph_energy (A := A) (ξ := ξ) hf (eps_pos _).le ha
      (fun x hx => hm x (mem_filter.mp hx).2)
    have hle : (S.card:ℝ) ≤ p :=
      Nat.cast_le.mpr (hs.le.trans ((card_le_univ A).trans_eq (ZMod.card _)))
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 3)
      (by positivity : 0 ≤ (2:ℝ)^(n*8+1))).trans ?_
    rw [eps,div_pow,one_pow,← pow_mul,div_mul_eq_mul_div,one_mul] at hi
    rw [pow_succ (2:ℝ),div_mul_eq_div_div,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm _ 2]
    exact hi
  obtain ⟨T,hT,hl,hu⟩ := bsg_diff (card_pos.mp (Nat.cast_pos.mp hpos))
    (by positivity) he'
  obtain ⟨B,hB,rfl⟩ := subset_points (vertical ξ) (A := A) hT
  have hd := growth _ _ _ _ hl hu rfl
  rw [points_card] at hd hl
  rw [points_card] at hl
  have hden : eps (n+(3+(n*8+1))) ≤ pr (· ∈ B) := by
    rw [Cube.le_pr,Counting.size,ZMod.card,show Counting.num (fun x => x ∈ B) = (B.card:ℝ) by simp [Counting.num]]
    rw [eps,pow_add,pow_add,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    rw [eps,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at ha
    apply (ha.trans (mul_le_mul_of_nonneg_right hl (by positivity))).trans
    exact le_of_eq (by ring)
  obtain ⟨D,hD,hdens,hfreq⟩ := thin (u := vertical ξ) (b := 26+(n*8+1)*10) hden hd
  refine ⟨D,fun x hx => (mem_filter.mp (hB (hD x hx))).2,
    (eps_le (by omega)).trans hdens,?_⟩
  intro x y z w hx hy hz hw hxy
  have h := hfreq x y z w hx hy hz hw hxy
  unfold vertical at h
  rw [← add_div,← add_div]
  exact congrArg (· / (p:ℝ)) (by exact_mod_cast h)

#print axioms line
end Cyclic.Orders.NearFour.Spectrum
end
