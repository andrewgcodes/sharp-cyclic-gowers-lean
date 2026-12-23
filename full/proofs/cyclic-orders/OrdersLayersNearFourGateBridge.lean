import OrdersLayersNearFourAxis
import OrdersCoordNearFourInterface
import OrdersUnitsNearFourAffine
import OrdersPeel

/-! The independent clock is the processed coordinate. The whole
candidate list depends only on the other coordinates. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Gate
open Gowers Gowers.Glue
open Sharp (eps)
set_option autoImplicit false
variable {p d b r s t A N : ℕ}

def siteGap (G : Gate r s) (i : Fin (d+1)) (v : X p d → Vec r) : DistFn p (d+1) :=
  fun x y => G.gap (v (eraseAxis i x)) (x i) (v (eraseAxis i y)) (y i)

theorem siteGap_model [NeZero p] (G : Gate r s) (i : Fin (d+1)) (v : X p d → Vec r)
    (hv : AffineLift v) (hr : r+1 ≤ A*t^(b+1)) (hs : s ≤ A*t^(b+1)) :
    D b t A (G.siteGap i v) := by
  let e : X p (d+1) →+ X p d := ⟨⟨eraseAxis i,rfl⟩,fun _ _ => rfl⟩
  refine ⟨r+1,s,hr,hs,G.toShearHom,fun x => input (v (eraseAxis i x)) (x i),?_,fun _ _ => rfl⟩
  exact (hv.comp e).cons (g := fun x => ((x i).val:ℝ)/p)
    (fun x y => AffineLift.clock (x i) (y i))

theorem axis_of_matches [NeZero p] {m : ℕ} {L : ℝ} (G : Gate r s) (i : Fin (d+1))
    {U : X p d → Prop} {ξ : X p d → ZMod p} (v : X p d → Vec r)
    {hm : (N+3)*(r+s) ≤ m} (hL : 1 ≤ L) (h : G.Matches N hm L)
    (hw : ∀ a, U a → ∃ x y, Nil.integral (x-v a) ∧ Nil.integral (y-G.J x) ∧
      ‖x‖ ≤ (2:ℝ)^N ∧ ‖y‖ ≤ (2:ℝ)^N ∧ G.α x y = ((ξ a).val:ℝ)) :
    CandidateAxis m ((2:ℝ)^N) L i (G.siteGap i v) ξ U := by
  refine ⟨one_le_pow₀ (by norm_num),hL,fun a => G.candidate N hm (v a),?_,?_⟩
  · intro a ha
    obtain ⟨x,y,hx,hy,hb,hc,he⟩ := hw a ha
    obtain ⟨j,hj,he'⟩ := G.witness N hm (v a) x y hx hy hb hc
    exact ⟨j,hj,phi_character ⟨0,by simpa only [Int.cast_zero,zero_mul,add_zero] using he'.trans he⟩⟩
  intro S _ _ a a' z y y' δ hδ hsmall hgap hsamp
  simp only [siteGap,erase_axis,axis_same] at hgap hsamp
  exact h (v a) (v a') y y' z z δ hδ hsmall hgap hsamp

lemma poly_size (hb : 1 ≤ b) (ht : 2 ≤ t) (hr : r ≤ A*t^(b+1)) (hs : s ≤ A*t^(b+1)) :
    r+s+2 ≤ 2^((2*A+4)*t^b) := by
  have h0 := Nat.one_le_pow (b+1) t (by omega)
  have h1 := Nat.one_le_pow b t (by omega)
  have h2 : t ≤ t^b := Nat.le_self_pow (by omega) _
  have hh : t^(b+1) ≤ 2^(t^b+t^b) := by
    rw [pow_succ,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (h2.trans Nat.lt_two_pow_self.le)
  calc
    _ ≤ (2*A+2)*t^(b+1) := by rw [add_mul,mul_assoc 2]; omega
    _ ≤ 2^(2*A+2) * 2^(t^b+t^b) := Nat.mul_le_mul Nat.lt_two_pow_self.le hh
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

def CaptureTheorem (b A : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {t r s p d : ℕ} [NeZero p], 2 ≤ t →
    r ≤ A*t^(b+1) → s ≤ A*t^(b+1) →
    ∀ (G : Gate r s) (i : Fin (d+1)) (E U : X p d → Prop) (ξ : X p d → ZMod p)
      (v : X p d → Vec r), AffineLift v → (∀ a, U a → E a) → eps (A*t^b) ≤ Cube.pr U →
      (∀ a, U a → ∃ x y, Nil.integral (x-v a) ∧ Nil.integral (y-G.J x) ∧
        ‖x‖ ≤ (2:ℝ)^(A*t^b) ∧ ‖y‖ ≤ (2:ℝ)^(A*t^b) ∧ G.α x y = ((ξ a).val:ℝ)) →
      AxisCapture b (D b) t C i E ξ

theorem capture_of_matching (b A : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ A) (h : MatchingTheorem) :
    CaptureTheorem b A := by
  obtain ⟨K,_,match'⟩ := h
  let a := 2*A+4
  let C := A+1+(a+3)*(A+A)+K*a
  have hA : A+1 ≤ C := by unfold C; omega
  refine ⟨C,by omega,?_⟩
  intro t r s p d _ ht hr hs G i E U ξ v hv hu hmass hw
  have ht' : t ≤ t^b := Nat.le_self_pow (by omega) _
  have hq : 1 ≤ t^(b+1) := Nat.one_le_pow _ _ (by omega)
  let N := a*t^b
  have hn : 2 ≤ N := ht.trans (ht'.trans (Nat.le_mul_of_pos_left _ (by unfold a; omega)))
  have hn' : A*t^b ≤ N := Nat.mul_le_mul_right _ (by unfold a; omega)
  let m := (N+3)*(r+s)
  have hM : m ≤ C*t^(2*b+1) := by
    calc
      _ ≤ ((a+3)*t^b) * ((A+A)*t^(b+1)) := Nat.mul_le_mul
        (by unfold N; rw [add_mul a 3]; omega) (by rw [add_mul];omega)
      _ = ((a+3)*(A+A))*t^(2*b+1) := by
        rw [mul_mul_mul_comm,← pow_add,show b+(b+1)=2*b+1 by omega]
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold C; omega)
  have hm : G.Matches N (m := m) le_rfl ((2:ℝ)^(K*N)) := match' G N hn (poly_size hb ht hr hs) (m := m) le_rfl
  have hsize := Nat.mul_le_mul_right (t^(b+1)) hA
  rw [add_mul,one_mul] at hsize
  refine ⟨U,_,m,_,(2:ℝ)^(K*N),hu,(eps_le (Nat.mul_le_mul_right _ (by omega))).trans hmass,
    G.siteGap_model i v hv (by omega) (by omega),hM,?_,
    G.axis_of_matches i v (one_le_pow₀ (by norm_num)) hm ?_⟩
  · apply pow_le_pow_right₀ (by norm_num)
    unfold N
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C; omega)
  intro x hx
  obtain ⟨u,w,h₁,h₂,h₃,h₄,h₅⟩ := hw x hx
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn'
  exact ⟨u,w,h₁,h₂,h₃.trans hh,h₄.trans hh,h₅⟩

#print axioms capture_of_matching
end Cyclic.Orders.NearFour.Gate
end
