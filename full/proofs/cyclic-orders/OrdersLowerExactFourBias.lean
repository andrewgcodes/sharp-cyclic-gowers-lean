import OrdersLowerExactFourAlgebra
import OrdersGowersExactFourBias
import OrdersGowersNearFour
import OrdersDescentExactFourEdge
import OrdersReturnNearFourStack
import OrdersReturnProb

/-! Condition on one edge coordinate and choose a guarded prediction
for the other. Kernel positivity lets us charge only the leakage
error on unmatched points. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.HallProof
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r n j h L : ℕ} [NeZero p]
  {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}
  {Z : ZMod p → Vec m} {T : Tri m} {s₁ s₂ : ZMod p}
  {f w : ZMod p → ℝ} {E : ZMod p × ZMod p → Prop}

def good (n : ℕ) (E : ZMod p × ZMod p → Prop) (u : ZMod p) :=
  eps (n+2) ≤ Cube.pr (fun a => E (a,u))

lemma swap_packet (hh : Packet n f γ χ Z T s₁ s₂ E) :
    Packet n f γ χ Z T s₂ s₁ (fun h => E h.swap) := by
  refine ⟨hh.lifts,hh.stable,hh.char,hh.clock,hh.symm,?_,?_⟩
  · exact hh.popular.trans_eq (Completion.iso (Equiv.prodComm _ _) E).symm
  rintro ⟨a,u⟩ he
  have hx := hh.measured (u,a) he
  have hv : (fun l => T l (edge Z s₂ a) (edge Z s₁ u)) =
      (fun l => T l (edge Z s₁ u) (edge Z s₂ a)) := funext fun _ => hh.symm _ _ _
  have hf : faceFn f ![a,u] = faceFn f ![u,a] := (Spectrum.face_two f _ _).trans
    (Spectrum.face_two' f _ _).symm
  simpa only [mass,freqMass,hv,hf] using hx

omit [NeZero p] in
lemma guarded_mono {w : ZMod p → ℂ} (hh : Stable ((2:ℝ)^n) Z w) (hle : n ≤ j) :
    Stable ((2:ℝ)^j) Z w := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hle
  refine ⟨hh.1,fun x => (hh.2.1 x).trans h,hh.2.2.1,?_⟩
  intro x y z he
  have he' := mul_le_mul_of_nonneg_right h (norm_nonneg z)
  obtain ⟨ha,hb⟩ := hh.2.2.2 x y z he
  exact ⟨ha.trans he',hb.imp_right fun hs => hs.trans he'⟩

lemma mass_up {h : ZMod p × ZMod p} {V : Vec m → ℝ} (hj : n ≤ j) :
    mass f h (Tracks γ χ (2^n) V) ≤ mass f h (Tracks γ χ (2^j) V) := by
  rw [Test.mass_eq,Test.mass_eq]
  refine sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left ?_ (Glue.mass_nn f _ _)
  have hsub : Tracks γ χ (2^n) V ξ → Tracks γ χ (2^j) V ξ := by
    intro ht x l v hl hv
    obtain ⟨i,hi⟩ := ht x l v hl hv
    exact ⟨i,hi.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
      (le_trans (norm_nonneg _) (le_max_left _ _)))⟩
  split_ifs <;> first | exact le_rfl | exact zero_le_one | contradiction | tauto

lemma weighted {b : ZMod p → Vec m} {w' : ZMod p → ℂ} {u : ZMod p}
    (hh : Packet n f γ χ Z T s₁ s₂ E) (hf : Glue.unit f)
    (hw : Kernel (Fin.append γ χ) h L w) (hnj : n ≤ j) (hj : 2*j+6 ≤ h)
    (hb : ∀ t, ‖w' t‖ ≤ 1) {P : ZMod p → Prop}
    (hit : ∀ a, P a → E (a,u) ∧ b a = edge Z s₁ a ∧ w' a = 1) :
    Cube.pr P * eps n - eps j ≤ 𝔼 a, ‖w' a‖^2 *
      Test.bias γ w f (a,u) (fun l => T l (b a) (edge Z s₂ u)) := by
  let V (a : ZMod p) := slice (T.flip) (edge Z s₂ u) (b a)
  have hm := hh.lifts.size.trans (hnj.trans Nat.lt_two_pow_self.le)
  have hpt (a : ZMod p) :
      (if P a then (1:ℝ) else 0) * eps n - eps j ≤
      ‖w' a‖^2 * Test.bias γ w f (a,u) (fun l => T l (b a) (edge Z s₂ u)) := by
    have hq : mass f (a,u) (Tracks γ χ (2^j) (V a)) - eps j ≤
        Test.bias γ w f (a,u) (fun l => T l (b a) (edge Z s₂ u)) :=
      kernel_lower hw hf hm hj (a,u) (V a)
    by_cases ha : P a
    · obtain ⟨he,hb',hw'⟩ := hit a ha
      rw [if_pos ha,hw',norm_one,one_pow,one_mul,one_mul]
      apply le_trans _ hq
      apply sub_le_sub_right
      apply le_trans _ (mass_up hnj)
      rw [show V a = slice (T.flip) (edge Z s₂ u) (b a) from rfl,hb']
      exact hh.measured _ he
    rw [if_neg ha,zero_mul]
    have hpos : 0 ≤ mass f (a,u) (Tracks γ χ (2^j) (V a)) := by
      rw [Test.mass_eq]
      apply sum_nonneg
      intro ξ _
      exact mul_nonneg (Glue.mass_nn _ _ _) (by split <;> norm_num)
    have hnon := (sub_le_sub_right hpos (eps j)).trans hq
    apply le_trans _ (mul_le_mul_of_nonneg_left hnon (sq_nonneg _))
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonpos_right
      (pow_le_one₀ (norm_nonneg _) (hb a) (n := 2)) (sub_nonpos.mpr (eps_pos _).le))
  have he := expect_le_expect (s := univ) (fun a _ => hpt a)
  rwa [expect_sub_distrib,Fintype.expect_const,← expect_mul,← pr_expect] at he

def biasBits (n : ℕ) := 16*(n+2)

theorem local_bias (hh : Packet n f γ χ Z T s₁ s₂ E) (hf : Glue.unit f)
    (hw : Kernel (Fin.append γ χ) h L w) (hh' : 2*biasBits n+6 ≤ h)
    {u : ZMod p} (hu : good n E u) :
    ∃ (b : ZMod p → Vec m) (w' : ZMod p → ℂ),
      Stable ((2:ℝ)^(biasBits n)) b w' ∧ (∀ a, Congruent γ a (b a)) ∧
      eps (biasBits n) ≤ 𝔼 a, ‖w' a‖^2 *
        Test.bias γ w f (a,u) (fun l => T l (b a) (edge Z s₂ u)) := by
  have hle := Nat.le_add_right n 2
  obtain ⟨b,w',hb,hc,hp⟩ := Guard.edge_section (by omega : 2 ≤ n+2)
    (PairProof.lift_up hh.lifts hle) (PairProof.stable_up hh.stable hle)
    hh.char s₁ _ hu
  refine ⟨b,w',guarded_mono hb (by unfold biasBits; omega),hc,?_⟩
  apply le_trans _ (weighted hh hf hw (by unfold biasBits; omega) hh' hb.2.2.1
    (P := fun a => E (a,u) ∧ b a = edge Z s₁ a ∧ w' a = 1) (fun _ h => h))
  have he := (mul_le_mul_of_nonneg_right hp (eps_pos n).le)
  have hs : eps (biasBits n) ≤ eps (12*(n+2)+n) / 2 := by
    rw [show eps (12*(n+2)+n) / 2 = eps (12*(n+2)+n+1) by
      rw [eps,eps,pow_succ,← div_div]]
    exact eps_le (by unfold biasBits;omega)
  rw [Return.eps_add] at hs
  linarith only [hs,he]

#print axioms local_bias
end Cyclic.Orders.NearFour.Exact.HallProof
end
