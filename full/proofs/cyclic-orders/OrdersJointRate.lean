import OrdersJointCyclic

noncomputable section
namespace Cyclic.Orders.Joint
open Gowers Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate NNReal
set_option autoImplicit false

theorem CyclicRate.normalized {k : ℕ} (h : CyclicRate k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U (k+1) f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(k-1) ∧
        ∃ G : Nil.Model d, G.step = k ∧ G.Realized ∧
          G.Rationality 1 ∧ G.PresentationHeight 1 ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, LipschitzWith L F ∧ G.WordLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * conj (F (QuotientGroup.mk (a^x.val)))‖ := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨NearFour.Parameter.constant 1 (k-1) C,NearFour.Parameter.one _ _ _ hC,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨t,ht,hη,hdim,hcorr⟩ := NearFour.Parameter.scale (b:=1) (e:=k-1) (E:=((k-1:ℕ):ℝ)) (by decide) (by simp) C hδ (hu.trans (Gowers.U_one_bound _ hf))
  rw [pow_one] at hη hcorr
  rw [Real.rpow_natCast] at hdim
  obtain ⟨d,hd,G,hstep,hG,a,ha,hret,F,L,hl,hw,hf',hρ⟩ := H t ht N f hf (hη.trans hu)
  exact ⟨d,(Nat.cast_le.mpr hd).trans hdim,G,hstep,hG,(G.rationality_iff _).mpr hG.lie_height,
    (G.presentation_iff _).mpr (by simpa using hG.group_height),a,ha,hret,F,L,hl,hw,hf',
    hcorr.trans hρ⟩

theorem CyclicRate.normalized_paper {k : ℕ} (h : CyclicRate k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (δ : ℝ), 0 < δ →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U (k+1) f →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (2/δ)^(k-1) ∧
        ∃ G : Nil.Model d, G.step = k ∧ G.Realized ∧ G.PaperPresentation ∧
        ∃ a : G.Point, a^N ∈ G.lattice ∧ (∀ i : ℕ, 0 < i → i < N → a^i ∉ G.lattice) ∧
        ∃ F : G.Space → ℂ, ∃ L : ℝ≥0, G.PaperLipschitz L F ∧
          (∀ x, ‖F x‖ + (L:ℝ) ≤ 1) ∧
          (δ/2)^C ≤ ‖𝔼 x, f x * F (QuotientGroup.mk (a^x.val))‖ := by
  obtain ⟨C,hC,H⟩ := h.normalized
  refine ⟨C,hC,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hstep,hG,_,_,a,ha,hret,F,L,hl,_,hf',hρ⟩ := H N δ hδ f hf hu
  exact ⟨d,hd,G,hstep,hG,G.paper_presentation hG,a,ha,hret,fun x => conj (F x),L,
    G.conjugate hl,fun x => by rw [Complex.norm_conj]; exact hf' x,hρ⟩

theorem CyclicRate.combined {k : ℕ} (h : CyclicRate k) : Goal.Combined (k+1) := by
  obtain ⟨C,hC,H⟩ := h.normalized
  refine ⟨C,fun _ => 1,hC,fun _ => le_rfl,?_⟩
  intro N _ δ hδ f hf hu
  obtain ⟨d,hd,G,hstep,hG,_,_,a,ha,hret,F,L,hl,hw,hf',hρ⟩ := H N δ hδ f hf hu
  have hL : (L:ℝ) ≤ 1 :=
    (le_add_of_nonneg_left (norm_nonneg (F (G.project 0)))).trans (hf' _)
  have hF (x) : ‖F x‖ ≤ 1 := (le_add_of_nonneg_right L.coe_nonneg).trans (hf' x)
  exact ⟨d,hd,G,hstep,hG,a,ha,fun _ => hret,F,L,hL,hF,hl,hw,fun _ => hf',hρ⟩


theorem combined_five_of_restart (h : Restart 4) : Goal.Combined 5 :=
  ((prime_four.next h).dyadic (by decide)).combined

theorem prime_of_restarts (h : ∀ k, 4 ≤ k → Restart k) (k : ℕ) (hk : 3 ≤ k) :
    Prime k := by
  induction k, hk using Nat.le_induction with
  | base => exact prime_four
  | succ k hk ih => exact ih.next (h (k+1) (by omega))

theorem combined_of_restarts (h : ∀ k, 4 ≤ k → Restart k) (s : ℕ) (hs : 4 ≤ s) :
    Goal.Combined s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  exact ((prime_of_restarts h k (by omega)).dyadic (by omega)).combined

#print axioms CyclicRate.normalized
#print axioms CyclicRate.normalized_paper
#print axioms combined_five_of_restart
#print axioms combined_of_restarts
end Cyclic.Orders.Joint
end
