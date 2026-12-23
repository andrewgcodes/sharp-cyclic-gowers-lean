import OrdersDescentExactFourVisible

/-! The one-edge consequence of the guarded extension. Selection
takes place before translation to smaller scales. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Cube Guard
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p m n : ℕ} [NeZero p] {Z : ZMod p → Vec m}

omit [NeZero p] in
lemma Guard.bound (hZ : Lifts n Z) (x) : ‖Z x‖ ≤ (2:ℝ)^n :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
    rw [Real.norm_eq_abs]; exact hZ.bound x i

lemma Guard.edge_int (hZ : Lifts n Z) (s x) : Nil.integral (edge Z s x - Z x) := by
  convert ineg (hZ.affineLift s x) using 1
  unfold edge
  abel

omit [NeZero p] in
lemma Guard.edge_bound (hZ : Lifts n Z) (s x) : ‖edge Z s x‖ ≤ 2*(2:ℝ)^n :=
  (norm_sub_le _ _).trans ((add_le_add (bound hZ _) (bound hZ _)).trans_eq (two_mul _).symm)

lemma Guard.big (hn : 2 ≤ n) : 16 * (2:ℝ)^n ≤ 2^(12*n) := by
  rw [show (16:ℝ) = 2^4 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma Guard.edge_section (hn : 2 ≤ n) {γ : Fin m → ZMod p} (hz : Lifts n Z)
    (hs : StableGrid n Z) (hc : ∀ x, Congruent γ x (Z x))
    (s : ZMod p) (P : ZMod p → Prop) (hp : eps n ≤ pr P) :
    ∃ (b : ZMod p → Vec m) (w : ZMod p → ℂ), Stable ((2:ℝ)^(12*n)) b w ∧
      (∀ x, Congruent γ x (b x)) ∧ eps (12*n) ≤
      pr (fun x => P x ∧ b x = edge Z s x ∧ w x = 1) := by
  obtain ⟨E,he,hg⟩ := hs
  obtain ⟨i,hi⟩ := select_fibre P (fun x (i : Index Z) => proposed E i x (edge Z s x))
    hp (fun x _ => propose (by omega) hz he (eligible_edge _ _))
  let S := {a | ∃ x, a = edge Z s x ∧ proposed E i x a}
  have hbig := big hn
  have hsmall : 10*((2:ℝ)^(12*n))⁻¹ ≤ eps n := by
    rw [← div_eq_mul_inv, eps,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show 0 < (2:ℝ)^n by positivity]
  have hS : Compatible S ((2:ℝ)^(12*n))⁻¹ := by
    rintro a ⟨x,_,hx⟩ b ⟨y,_,hy⟩ v hv hd
    exact proposal_eq (n:=n) hg hx hy hv (hd.trans hsmall) hz.affineLift
  have hb : ∀ a ∈ S, ‖a‖ ≤ (2:ℝ)^(12*n)/2 := by
    rintro _ ⟨x,rfl,_⟩
    exact (edge_bound hz _ _).trans (by linarith [show 0 < (2:ℝ)^n by positivity])
  have h4 : 4 ≤ (2:ℝ)^(12*n) := by
    exact (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  obtain ⟨b,w,hs',hb',hit⟩ := Guard.extend hS h4 hb hz.affineLift
  refine ⟨b,w,hs',fun x j => ?_,?_⟩
  · obtain ⟨a,ha⟩ := hb' x j
    obtain ⟨c,hc'⟩ := hc x j
    rw [Pi.sub_apply] at ha
    exact ⟨a+c,by rw [Int.cast_add,←ha,←hc']; ring⟩
  rw [show 12*n = n+11*n by omega]
  apply hi.trans
  apply pr_mono
  rintro x ⟨hP,hx⟩
  have h := hit x _ ⟨x,rfl,hx⟩ 0 (by rw [add_zero]; exact edge_int hz _ _)
    (by rw [norm_zero]; positivity)
  exact ⟨hP,by simpa using h.1,h.2⟩

theorem stable_edge :
    ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p m : ℕ} [NeZero p], 2 ≤ n →
    ∀ {γ : Fin m → ZMod p} {Z : ZMod p → Vec m}, Lifts (A*n) Z →
      StableGrid (A*n) Z → (∀ x, Congruent γ x (Z x)) →
      ∀ (s : ZMod p) (P : ZMod p → Prop), eps (A*n) ≤ pr P →
        ∃ (b : ZMod p → Vec m) (w : ZMod p → ℂ), Stable ((2:ℝ)^(C*n)) b w ∧
          (∀ x, Congruent γ x (b x)) ∧ eps (C*n) ≤
          pr (fun x => P x ∧ b x = edge Z s x ∧ w x = 1) := by
  intro A hA
  refine ⟨12*A,by omega,?_⟩
  intro n p m _ hn γ Z hz hs hc s P hp
  rw [mul_assoc]
  exact edge_section (hn.trans (Nat.le_mul_of_pos_left n hA)) hz hs hc s P hp

#print axioms stable_edge
end Cyclic.Orders.NearFour.Exact
end
