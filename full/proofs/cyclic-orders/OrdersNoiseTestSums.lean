import OrdersNoiseInputSeed

/-! Select all successful tuples at once. Their
intersections can be tested with arbitrary distributions. The
same bound holds for the entropy increase at every allowed
convolution power. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}
variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}
variable {d e r R : ℕ} {U : Fin d → G} {W : Fin e → G} {A : ℕ → G → Prop}

section
variable [Nonempty I]

theorem conclude (P : I → Fin d → G) (W : Fin e → G)
    (hB : 1 ≤ B) (hT : B*(B*(B*T)) ≤ 2^R)
    (hb : ((R:ℝ)+2)*(d+e)+ε < (B:ℝ)*ε) (hp : 0 < ε)
    (hA : Mask.Additive A) (η : Law G) (hη : cap η (A (B*(B*(B*T)))) ≤ ε)
    (hL : 2 ≤ L) (hn : B^(2*m)*n ≤ T)
    (hf : (((R:ℝ)+2)*d+ε)/L^m + 6*ε ≤ 1/100000)
    {J : ℝ} (hJ : ((R:ℝ)+2)*e+ε + L*(((R:ℝ)+2)*d+ε) ≤ J) :
    ∃ Z : Law G, (∃ U, Z = η.conv U) ∧
      (∀ j, 1 ≤ j → j ≤ B → (convPow Z j).H ≤ (convPow η j).H + J) ∧
      99/100 ≤ Cube.pr (fun a : Fin (m+1) → I =>
        cap Z (common (fun i => expand (P i) (expand W A)) a n) ≤ 1/1000) := by
  obtain ⟨Z₀,Y,h,h₀,hY⟩ := seed_boxes hB hT hb hp P W hA η hη
  have hl : 0 < L := by linarith
  obtain ⟨Z,hZ,hs,hh⟩ := settle Y B hl hp (η.conv Z₀)
  have hphi : Mask.phi Y (η.conv Z₀) ≤ ((R:ℝ)+2)*d+ε := expect_le univ_nonempty (fun i _ => hY i)
  refine ⟨Z,?_,?_,excellent ((h.iterate hZ hs hL hB hn).trans
    ((add_le_add (div_le_div_of_nonneg_right hphi (by positivity)) le_rfl).trans hf))⟩
  · obtain ⟨U,hu⟩ := hZ
    exact ⟨Z₀.conv U,hu.trans (Law.conv_assoc ..)⟩
  intro j hj hj'
  have h₁ := hh j hj hj'
  have h₂ := h₀ j hj hj'
  have h₃ := mul_le_mul_of_nonneg_left hphi hl.le
  linarith only [h₁,h₂,h₃,hJ]

#print axioms conclude
end

/-! Test many different successful tuples at the
same time by using independent coefficient choices. Each term
costs at most its own conditional increment. -/
section
lemma cost_pair (Z W P Q : Law G) :
    (Z.conv W).cost (P.conv Q) ≤ Z.cost P + W.cost Q := by
  have h₁ := Law.diminish Z W P
  have h₂ := Law.diminish W (Z.conv P) Q
  rw [← Law.conv_assoc,Law.conv_comm W Z] at h₂
  unfold Law.cost at *
  rw [← Law.conv_assoc]
  linarith only [h₁,h₂]

def product : (k : ℕ) → (Fin k → Law G) → Law G
  | 0, _ => Law.pure 0
  | k+1, f => (product k (fun i => f i.succ)).conv (f 0)

lemma product_cost (k : ℕ) (f : Fin k → Law G) (h : ∀ i, Z.cost (f i) ≤ ε) :
    (convPow Z k).cost (product k f) ≤ k*ε := by
  induction k with
  | zero => simp [product,Law.cost]
  | succ k ih =>
    rw [product,convPow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (cost_pair ..).trans (add_le_add (ih _ fun i => h i.succ) (h 0))

theorem payment {η : Law G} {J : ℝ} (hZ : ∃ U, Z = η.conv U)
    (hH : (convPow Z n).H ≤ (convPow η n).H + J)
    (f : Fin n → Law G) (hf : ∀ i, Z.cost (f i) ≤ ε) :
    (convPow η n).cost (product n f) ≤ J + n*ε := by
  have hh := product_cost n f hf
  obtain ⟨U,rfl⟩ := hZ
  have h₀ := Law.cost_nonneg ((convPow η n).conv (product n f)) (convPow U n)
  unfold Law.cost at hh h₀ ⊢
  rw [convPow_conv] at hh hH
  rw [Law.conv_assoc,Law.conv_comm (product n f),← Law.conv_assoc] at h₀
  linarith

#print axioms product_cost
#print axioms payment
end

end Cyclic.Orders.Joint.Smoothed
end
