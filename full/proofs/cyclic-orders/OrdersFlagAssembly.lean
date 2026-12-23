import OrdersFlagRestart
import OrdersCoefficientsFlag
import OrdersGowersFlag
import OrdersApexFlag
import OrdersOrderedNearFour
import OrdersCoordFlagDecoder

/-! The box input and the projected graph have different width
budgets. Only the final smoothing and the product of observations
use the full t^(2*r) positions. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false

theorem Packet.mono {p m d r n N : ℕ} [NeZero p] {f : ZMod p → ℂ}
    {γ : Fin m → ZMod p} {χ : Fin d → ZMod p} {Z : ZMod p → Vec m}
    {T : Tensor r m} {s : X p r} {E : X p r → Prop} {ξ : X p r → ZMod p}
    (h : Packet n f γ χ Z T s E ξ) (hn : n ≤ N) : Packet N f γ χ Z T s E ξ := by
  refine ⟨h.lifts.mono hn,h.char,h.clock,h.symm,(eps_le hn).trans h.popular,
    fun a ha => (eps_le hn).trans (h.heavy a ha),?_⟩
  intro a ha u l v hl hv
  obtain ⟨i,hi⟩ := h.tracks a ha u l v hl hv
  exact ⟨i,hi.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) (le_max_of_le_left (norm_nonneg _)))⟩

def Output {p : ℕ} [NeZero p] (r C t : ℕ) (f : ZMod p → ℂ) :=
  ∃ Q : ZMod p → ℂ, Bdd Q ∧ Observation (r+1) C (C*t^(2*r)) (C*t^2) Q ∧
    eps (C*t^2) ≤ U (r+1) (fun x => f x * Q x)

def OrdinaryRestart (r : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p m d : ℕ} [Fact (Nat.Prime p)], R ≤ p → d ≤ A*t^(2*r) →
    ∀ {f : ZMod p → ℂ} {U : Fin m → ZMod p} {Z : ZMod p → Vec m}
      {y : X p r → Fin r → Vec m} {P : Form r m}
      {L : X p r → Vec m →ₗ[ℝ] ℝ} {E : X p r → Prop}
      {ξ : X p r → ZMod p} {V : Fin d → ZMod p},
      Bdd f → Ordinary (A*t^2) U Z y P L E →
      (∀ h, E h → eps (A*t^2) ≤ ‖hat (der f h) (ξ h)‖ ∧
        InBox V (A*t^2) (ξ h - rounded U (L h))) →
      Output r C t f

theorem ordinary_restart_of_corner {r : ℕ} (H : ChosenCorner r) : OrdinaryRestart r := by
  intro A ha
  obtain ⟨B,hB,h⟩ := H A ha
  obtain ⟨C,_,hb⟩ := box_restart r B hB
  let J := B+C
  let D := B+B+C+1
  refine ⟨D,by unfold D; omega,fun t ht => ?_⟩
  obtain ⟨R,hR⟩ := h t ht
  refine ⟨max R (r+2),?_⟩
  intro p m d _ hp hd f U Z y P L E ξ V hf ho he
  obtain ⟨q,k,W,hq,hobs,hk,hm⟩ := hR (le_of_max_le_left hp) hd hf ho he
  have hq' : Bdd (fun x => conj (q x)) := fun x => by rw [Complex.norm_conj];exact hq _
  have hf' : Bdd (fun x => f x * conj (q x)) := fun x => by
    rw [norm_mul];exact mul_le_one₀ (hf x) (norm_nonneg _) (hq' x)
  obtain ⟨v,hv,hbohr,hu⟩ := hb ht (le_of_max_le_right hp) hk hf' hm
  have h₁ : B ≤ D := by unfold D; omega
  have h₂ : C ≤ D := by unfold D; omega
  have h₃ : B ≤ J := Nat.le_add_right ..
  have h₄ : C ≤ J := Nat.le_add_left ..
  have h₅ := hobs.conj.mono h₁ le_rfl (Nat.mul_le_mul_right (t^2) h₃)
  have h₆ := hbohr.mono (hB.trans h₁) hk (Nat.mul_le_mul_right (t^2) h₄)
  refine ⟨fun x => conj (q x) * v x,?_,?_,?_⟩
  · intro x
    rw [norm_mul]
    exact mul_le_one₀ (hq' x) (norm_nonneg _) (hv x)
  · apply (Observation.mul hq' hv h₅ h₆).mono le_rfl
    · rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by unfold D;omega)
    · calc
        _ ≤ J*t^2+1*t^2 := Nat.add_le_add le_rfl (by rw [one_mul]; exact Nat.one_le_pow _ _ (by omega))
        _ ≤ D*t^2 := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (by unfold D J;omega)
  · apply (eps_le (Nat.mul_le_mul_right (t^2) h₂)).trans
    simpa only [mul_assoc] using hu

def SingleGraph (r : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p m d : ℕ} [Fact (Nat.Prime p)], R ≤ p → d ≤ A*t^(r+1) →
    ∀ {f : ZMod p → ℂ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
      {Z : ZMod p → Vec m} {T : Tensor r m} {b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ}
      {E : X p r → Prop} {ξ : X p r → ZMod p},
      Bdd f → Graph (A*t^2) f γ χ Z T b E ξ → Output r C t f

theorem single_graph_of_restart {r : ℕ} (hr : 2 ≤ r) (ho : OrdinaryRestart r) :
    SingleGraph r := by
  intro A ha
  obtain ⟨B,_,hs⟩ := symmetrize r hr A ha
  obtain ⟨J,hJ,hp⟩ := ordinary r hr (A+B) (by omega)
  obtain ⟨C,hC,hc⟩ := ho J hJ
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨R,hR⟩ := hp t ht
  obtain ⟨S,hS⟩ := hc t ht
  refine ⟨max (r+1) (max R S),?_⟩
  intro p m d _ hlarge hd f γ χ Z T b E ξ hf hg
  obtain ⟨hl,hm⟩ := max_le_iff.mp hlarge
  obtain ⟨T',s,E',ξ',packet⟩ := hs hl ht hd hf hg
  have hd' := hd.trans (Nat.mul_le_mul_right _ (Nat.le_add_right A B))
  have ht' := Nat.mul_le_mul_right (t^2) (Nat.le_add_left B A)
  obtain ⟨k,e,U,Y,y,P,L,F,V,he,hord,hmass⟩ :=
    hR (le_of_max_le_left hm) hd' hf (packet.mono ht')
  exact hS (le_of_max_le_right hm) he hf hord hmass

#print axioms ordinary_restart_of_corner
#print axioms single_graph_of_restart
end Cyclic.Orders.Flag
end
