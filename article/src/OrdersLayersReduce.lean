import OrdersLayersOperator

/-! Quantitative use of the paired operator at any requested layer.
All estimates are expressed in the original scale n, even when the
current integral is only bounded below by eps (P*n). -/
noncomputable section
namespace Cyclic.Orders.Nil.Layers
open Module
open Sharp (eps)
set_option autoImplicit false
variable {d k j n a p m r R P : ℕ} {G : Model d}

lemma scaled_le (hp : 1 ≤ p) (hn : 1 ≤ n) (hk : m ≤ k) (hr : m ≤ r)
    (h : a*p^k ≤ R) : a*(p*n)^m ≤ R*n^r := by
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hk)).trans h)
    (Nat.pow_le_pow_right hn hr)

def Reduction (k j P R : ℕ) : Prop :=
  ∀ {d n : ℕ}, 2 ≤ n → ∀ (G : Model d), G.step = k →
    ∀ F : G.Readout, (∀ x, ‖F x‖ ≤ 1) → eps (P*n) ≤ ‖G.meanCube (k+1) F‖ →
      ∃ (e : ℕ) (Q : Model e), Q.step = k ∧
        (∃ (π : G.Hom Q) (hπ : Model.Strict π), (π.logQ hπ.cont).ker ≤ G.layerQ j) ∧
        finrank ℚ (Q.layerQ j) ≤ R*n^(k-j) ∧ (j = 2 → Q.HasCentralizer (R*n^(k-1))) ∧
        ∃ b : Q.Readout, (∀ x, ‖b x‖ ≤ 1) ∧ eps (R*n) ≤ ‖Q.meanCube (k+1) b‖ ∧
          ∀ C, Compressed Q b k n C → Compressed G F k n (C+R)

theorem reduce (hk : 2 ≤ k) (hj : 2 ≤ j) (hp : 1 ≤ P) (ih : HaarBoundExact (k-1)) :
    ∃ R, 1 ≤ R ∧ Reduction k j P R := by
  obtain ⟨a,ha,low⟩ := ih
  let p := 3*P*2*2^k
  let R := a*p^k + a*p*2^(k+1)
  have hp' : 1 ≤ p := by unfold p; exact Nat.succ_le_of_lt (by positivity)
  have hR : a*p^k ≤ R := Nat.le_add_right _ _
  refine ⟨R,le_trans (by exact Nat.succ_le_of_lt (by positivity)) hR,?_⟩
  intro d n hn G hs F hf h
  have hn' : 2 ≤ P*n := hn.trans (Nat.le_mul_of_pos_left _ hp)
  have htop : eps (P*n) ≤ ‖G.meanCube (G.step+1) F‖ := by rwa [hs]
  obtain ⟨χ,hχ⟩ := G.top_selection (by omega) F hf hn' htop
  rw [hs] at hχ
  have he : p*n = 3*(P*n)*2*2^k := by unfold p; ring
  have hlow' : HaarAtExact (k-1) (3*(P*n)*2*2^k) (fun i => a*(p*n)^(k-1-i))
      (a*(p*n)^(k-1-1)) (eps (a*(p*n))) := by
    rw [← he]
    exact low (hn.trans (Nat.le_mul_of_pos_left _ hp'))
  obtain ⟨e,Q,hq,hπ,hd,hc,b,hb,hm,back⟩ :=
    Pair.partial_quotient (by omega) hj hs hlow' (eps_pos _) _
      (G.topAction.mode_bound F hf χ) (G.top_pure F χ) hχ
  have hd' (i : ℕ) : a*(p*n)^(k-1-i) ≤ R*n^(k-i) :=
    scaled_le hp' (by omega) (by omega) (by omega) hR
  refine ⟨e,Q,hq,hπ,hd.trans (scaled_le hp' (by omega) (by omega) (by omega) hR),
    ?_,b,hb,?_,?_⟩
  · intro h2
    obtain ⟨K,hK,hc'⟩ := hc h2
    exact ⟨K,hK.trans (hd' 1),hc'⟩
  · rw [← eps_pow,show a*(p*n)*2^(k+1) = a*p*2^(k+1)*n by ring] at hm
    exact (eps_le (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))).trans hm
  intro C hcap
  apply G.topAction.capture_exact F χ
  apply (back hcap).mono
  · intro i _
    rw [add_mul]
    exact Nat.add_le_add_left (hd' i) _
  · rw [add_mul]
    exact Nat.add_le_add_left (hd' 1) _
  · exact eps_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

#print axioms reduce
end Cyclic.Orders.Nil.Layers
end
