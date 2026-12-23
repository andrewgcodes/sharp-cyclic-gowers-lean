import PartnersStep
import PartnersEvaluation
import NetworkCompare

/-! From a single common input to one output box. -/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners
open Counting Cube Network.Compare
set_option autoImplicit false
open Short Records
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n m b k d r : ℕ} {K R : ℝ} {B : H → H → V} {S : H → Prop}
  {W : Fin k → V} {T : H → Vec d} {P : H → Map d V} {U : H → Fin r → V}
  {A₁ A₂ A₃ : H → Forms (X d)} {Z Z' : Forms (X d)} {L : Finset V}
  {J₁ J₂ J₃ : Triple H → Map d V} {E : Triple H → Prop}

set_option exponentiation.threshold 1024

lemma observed_height (hn : 2 ≤ n) : n^270 ≤ resultBits n := by
  refine le_trans ?_ (form_result n)
  unfold formBits
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

lemma observed_rank (hn : 2 ≤ n) (hd : d ≤ n) (hk : k ≤ n) :
    k + 20*(d+1)*d ≤ resultBits n := by
  have hn5 := le_trans (by decide : 20 ≤ 2^5) (Nat.pow_le_pow_left hn 5)
  have hd2 : d+1 ≤ n^2 := by nlinarith
  have h8 : 20*(d+1)*d ≤ n^8 :=
    (Nat.mul_le_mul (Nat.mul_le_mul hn5 hd2) hd).trans_eq (by ring)
  have h8' := hk.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  exact (Network.plus_bound hn h8' h8).trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 8+1 ≤ 270)).trans (observed_height hn))

def stageHeight (n : ℕ) := fullHeight (resultBits n)
def stageRank (n : ℕ) := coverRank fullLoss (stageHeight n)
def stageBits (n : ℕ) := coverBits fullLoss fullBits (stageHeight n)
def stageExpense := 1+(fullLoss+fullLoss)
def stageLoss := Denom.Exact.metricLoss fullLoss

theorem observed_rows {F : Finset (H → V)} {A : Finset V}
    (g : Given n K B S T P W) (hkn : K ≤ 2^n)
    (hk : k ≤ n) (hF : len F ≤ K) (ha : Available K B F) (hS : size H/K ≤ num S)
    (hA : A.card ≤ 2^n) (hP : ∀ x, S x → BoundedColumns A (P x)) :
    Cover B K stageLoss stageExpense (stageRank n) (stageBits n) := by
  obtain ⟨E,p,q,r,s,A₁,A₂,A₃,U,L,he,hframe,h₁,h₂,h₃,hw,hl,hv⟩ :=
    compare_explicit g.hn g.hd g.hk hF ha hS g.hT hA hP g.obs
  have hK := pow_le_pow_right₀ (one_le_two.trans g.hk) (by decide : 16 ≤ 18)
  obtain ⟨J₁,J₂,J₃,h⟩ := start g (observed_height g.hn) he
    (A₁ := A₁) (A₂ := A₂) (A₃ := A₃)
    (fun a => (h₁ a).mono le_rfl hK) (fun a => (h₂ a).mono le_rfl hK)
    (fun a => (h₃ a).mono le_rfl hK) hv
  obtain ⟨i,j,l,Z,Y,hy,h'⟩ := remove_partners g h hw hframe
  have h'₁ := fullHeight_ge (resultBits n)
  have h'₂ := (le_form n).trans ((form_result n).trans h'₁)
  exact finish g hkn h' (by decide) ((observed_rank g.hn g.hd hk).trans h'₁) (hk.trans h'₂)
    (hA.trans (Nat.pow_le_pow_right (by decide) h'₂))
    (hl.trans (Nat.pow_le_pow_right (by decide) h'₁)) hP (fun t ht => (hframe _ (hy _ ht)).1.1)

#print axioms observed_rows

end Cyclic.Partners
end
