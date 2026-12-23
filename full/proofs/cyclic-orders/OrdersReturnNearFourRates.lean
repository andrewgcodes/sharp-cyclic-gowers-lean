import OrdersReturnNearFourTest

/-! Rate assembly, with the length test chosen after the ternary
partitions and before either output capacity cost. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}

lemma small_rank (hb : 1 ≤ b) {K : ℕ} (ht : 2 ≤ t) (hd : d ≤ K*t^(b+1)) :
    d ≤ 2^((K+2)*t^b) := by
  have ht' := Nat.le_self_pow (by omega : b ≠ 0) t
  have hh : 1 ≤ t^b := by omega
  apply hd.trans
  rw [pow_succ,add_mul,two_mul,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans
    (power_mono (Nat.le_mul_of_pos_right K hh)))
    (Nat.mul_le_mul Nat.lt_two_pow_self.le (ht'.trans Nat.lt_two_pow_self.le))

def Matching (b : ℕ) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {j l : ℕ}, j ≤ A*t^b → l ≤ A*t^b → ∀ {F : ZMod p → ZMod p → ℝ},
      Palette j F → Private l F →
      ∃ d ≤ C*t^(b+1), ∃ m ≤ C*t^b, Nonempty (Matched m d F)

theorem matching (hb : 1 ≤ b) (h₁ : First b) (h₂ : Triples b)
    (h₃ : CornerStage) (hw : Readout) : Matching b := by
  intro A ha
  obtain ⟨B,hB,hf⟩ := h₁ A ha
  obtain ⟨C,hC,ht⟩ := h₂ B (ha.trans hB)
  obtain ⟨M,hM,hg⟩ := h₃ (B+C) (by omega)
  let L := 4*M
  have hl : 1 ≤ L := by unfold L; omega
  obtain ⟨D,hD,hd⟩ := hf (2*L) (by omega)
  obtain ⟨K,hK,hk⟩ := ht L D hl hD
  let R := 4*M + K + 7 + C + (4*K+2)
  obtain ⟨J,hJ,hj⟩ := hw R (by unfold R; omega)
  refine ⟨4*K+J,by omega,?_⟩
  intro t ht'
  have hn : 2 ≤ t^b := ht'.trans (Nat.le_self_pow (by omega) t)
  obtain ⟨p₀,hp₀⟩ := hd t ht'
  obtain ⟨p₁,hp₁⟩ := hk t ht'
  obtain ⟨p₂,hp₂⟩ := hj _ hn
  refine ⟨max (max p₀ p₁) p₂,?_⟩
  intro p _ hp j l h₄ h₅ F P G
  rw [max_le_iff,max_le_iff] at hp
  obtain ⟨r,d,Y,hd,hY,hy,⟨hS⟩⟩ := hp₀ hp.1.1 h₄ h₅ P G
  rw [Nat.mul_assoc 2 L] at hS
  have hAB := Nat.mul_le_mul_right (t^b) hB
  obtain ⟨k,hk,⟨hT⟩⟩ := hp₁ hp.1.2 (h₄.trans hAB) (h₅.trans hAB) P G hd hS
  have hBC : B*t^b ≤ (B+C)*t^b := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  obtain ⟨X,hX⟩ := hg _ hn (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    (lift_up hY hBC) (stable_up hy hBC) hT
  have hm : 1 ≤ M*t^b := Nat.mul_pos (by omega) (by omega)
  obtain ⟨U,⟨hu⟩⟩ := surface hT hm (by rw [show L = 4*M from rfl,mul_assoc]) hX
  have hkk : k+k+k+k ≤ 4*K*t^(b+1) := by rw [mul_assoc]; omega
  have hh := (small_rank hb ht' hkk).trans
    (power_mono (Nat.mul_le_mul_right (t^b) (by unfold R; omega : 4*K+2 ≤ R)))
  have hc : 4*(M*t^b) ≤ R*t^b := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold R; omega)
  have he : K*t^b+7 ≤ R*t^b := by
    unfold R
    simp only [add_mul]
    omega
  have hc' := Nat.mul_le_mul_right (t^b) (by unfold R; omega : C ≤ R)
  exact ⟨_,hkk.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),_,
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _),hp₂ hp.2 hm hc he hc' hh hu⟩

theorem conclude (hb : 1 ≤ b) (ht : TaggedLifts) (h : Matching b) (hr : Recovery) :
    Pairs b := by
  intro A ha
  obtain ⟨C,hC,hP⟩ := initial
  obtain ⟨D,hD,hd⟩ := private_rows ht (C*A) (Nat.mul_pos hC ha)
  obtain ⟨E,hE,he⟩ := h (C*A+D) (by omega)
  obtain ⟨L,hL,hl⟩ := hr (C*A+E) (by omega)
  refine ⟨L+E,by omega,?_⟩
  intro t ht'
  have hn : 2 ≤ t^b := ht'.trans (Nat.le_self_pow (by omega) t)
  obtain ⟨R,hR⟩ := he _ ht'
  refine ⟨R,?_⟩
  intro p _ hp D₀ q hgood hq
  obtain ⟨F,⟨P⟩,hs⟩ := hP (hn.trans (Nat.le_mul_of_pos_left _ ha)) D₀ q hgood hq
  rw [← mul_assoc] at P hs
  obtain ⟨M⟩ := hd hn P
  obtain ⟨d,hd,m,hm,⟨N⟩⟩ := hR hp (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) P M
  have h₀ := Nat.mul_le_mul_right (t^b) (Nat.le_add_right (C*A) E)
  have h₁ := hm.trans (Nat.mul_le_mul_right _ (Nat.le_add_left E (C*A)))
  have h' := hl _ hn h₀ h₁ P N hq ((eps_le h₀).trans hs)
  obtain ⟨S,hS,hp',r,s,Z,Y,U,V,W,hZ,hY,hw⟩ := h'.mono
    (Nat.mul_le_mul_right (t^b) (Nat.le_add_right L E))
  exact ⟨S,hS,hp',r,s,d,Z,Y,U,V,W,hZ,hY,hd.trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)),hw⟩

#print axioms matching
#print axioms conclude
end PairProof
end Cyclic.Orders.NearFour
end
