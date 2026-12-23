import OrdersGowersFlagOffset
import OrdersFibreExactFour

/-! A common kernel budget works for both averaging operations. Its
precision pays for the full fixed-order power loss before any offset
is selected. -/
noncomputable section
namespace Cyclic.Orders.Flag.Freeze
open Finset Gowers Weights
open NearFour (Vec)
open NearFour.Exact (Kernel Kernels)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

def Amplifies (r C : ℕ) : Prop :=
  ∀ {p m d j : ℕ} [Fact (Nat.Prime p)], 2 ≤ j → m+d ≤ 2^j →
    ∀ {f : ZMod p → ℂ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
      {Z : ZMod p → Vec m} {T : Tensor r m} {b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ},
      Bdd f → Proper b → Strong j (der f) γ χ (input T Z b) →
      ∃ s, Strong (C*j) (der f) γ χ (shifted T Z s) ∧
        (PhaseJensen p r m → ∃ (a : X p r) (y : Fin (copiesDiag r) → ZMod p),
          Strong (C*j) (der f) γ χ (phase (shifted T Z s) a y (commonSlope r)))

private lemma budget (P c : ℕ) (hP : 1 ≤ P) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ j : ℕ, 2 ≤ j →
      let l := (2*j+1) * P
      let n := 2*(l+2)+6
      2*(2*j+1)+6 ≤ n ∧ j ≤ l ∧ l+2+c*n+1 ≤ C*j := by
  let C := 3*P+3+c*(6*P+10)
  refine ⟨C,by unfold C; omega,?_⟩
  intro j hj l n
  have hl : 2*j+1 ≤ l := Nat.le_mul_of_pos_right _ hP
  have hu : l ≤ 3*P*j :=
    (Nat.mul_le_mul_right P (show 2*j+1 ≤ 3*j by omega)).trans_eq (by ring)
  have hv : n ≤ (6*P+10)*j := by
    unfold n
    rw [Nat.add_mul,Nat.mul_assoc 6]
    rw [Nat.mul_assoc 3] at hu
    omega
  have hh := Nat.mul_le_mul_left c hv
  unfold C
  rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc c]
  unfold n at *
  omega

lemma amplify (r : ℕ) (hr : 1 ≤ r) (hk : Kernels) :
    ∃ C : ℕ, 1 ≤ C ∧ Amplifies r C := by
  obtain ⟨c,_,H⟩ := hk
  let P := 2^r * (2^r * copiesDiag r)
  have hc : 1 ≤ 2^r * copiesDiag r := Nat.mul_pos (by positivity) (pow_pos (Nat.factorial_pos _) _)
  have hp : 1 ≤ P := Nat.mul_pos (by positivity) hc
  obtain ⟨C,hC,hb⟩ := budget P c hp
  refine ⟨C,hC,?_⟩
  intro p m d j _ hj hd f γ χ Z T b hf hproper hs
  let l := (2*j+1)*P
  let n := 2*(l+2)+6
  obtain ⟨h₁,h₂,h₃⟩ := hb j hj
  have hdim : m+d ≤ 2^l := hd.trans (Nat.pow_le_pow_right (by decide) h₂)
  obtain ⟨w,hw⟩ := H (by unfold n;omega : 2 ≤ n)
    (hdim.trans (Nat.pow_le_pow_right (by decide) (by unfold n; omega))) (Fin.append γ χ)
  have hlow : eps (2*j+1) ≤ testMean γ w f (input T Z b) := by
    rw [mean_eq_score]
    exact score_lower hw (der_bound hf) ((Nat.le_add_right _ _).trans hd) h₁ hs
  have hhigh (V : X p r → Vec m →ₗ[ℝ] ℝ) (h : eps l ≤ testMean γ w f V) :
      Strong (C*j) (der f) γ χ V := by
    rw [mean_eq_score] at h
    exact (score_upper hw (der_bound hf) hdim le_rfl h).mono h₃
  obtain ⟨s,hs⟩ := proper hr γ hw.pos hw.mean hf T Z b hproper
  have hs' := (pow_le_pow_left₀ (eps_pos _).le (hlow.trans (le_abs_self _)) _).trans hs
  rw [← eps_pow] at hs'
  refine ⟨s,hhigh _ ((eps_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hc))).trans hs'),?_⟩
  intro hJ
  obtain ⟨a,y,hy⟩ := diagonal hJ γ hw.pos hw.mean hf (shifted T Z s)
  refine ⟨a,y,hhigh _ ?_⟩
  rw [show l = (2*j+1)*2^r*(2^r*copiesDiag r) by unfold l P; rw [Nat.mul_assoc],eps_pow]
  exact (pow_le_pow_left₀ (eps_pos _).le (hs'.trans (le_abs_self _)) _).trans hy

#print axioms amplify
end Cyclic.Orders.Flag.Freeze
end
