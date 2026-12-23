import SharpObstructionCover
import SharpGowersObstruction
import SharpPartnersPure
import SharpControlSegmentSpace

/-! Correlation tends uniformly to zero even when the approximating
polynomial morphism, its model, and its readout all vary with the prime. -/
noncomputable section
namespace Cyclic.Sharp.Obstruction
open Coord Balance Finset
open scoped Classical BigOperators NNReal ComplexConjugate
set_option autoImplicit false
variable {r d p : ℕ} {u : ∀ p : ℕ, [NeZero p] → Cycle (model r) p}

def MorphismCancel (D : ℕ) (f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ) : Prop :=
  ∀ (M : ℕ) (L : ℝ≥0) (ε : ℝ), 0 < ε →
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ d, d < D → ∀ G : Model d, G.PresentationHeight M →
        ∀ g : ZMod p → Vec d, G.Polynomial g → ∀ F : G.Space → ℂ,
          (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
            ‖𝔼 x, f p x * conj (F (G.project (g x)))‖ ≤ ε

theorem MorphismCancel.linear {D : ℕ} {f : ∀ p : ℕ, [NeZero p] → ZMod p → ℂ}
    (h : MorphismCancel D f) : LinearCancel D f :=
  linear_of_morphism (fun M L ε _ => h M L ε)

lemma compare_pairing [NeZero p] (f g s t : ZMod p → ℂ)
    (hs : ∀ x, ‖s x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    {η : ℝ} (he : (𝔼 x, ‖f x - g x‖) ≤ η) (ht : ∀ x, ‖s x - t x‖ ≤ η)
    (hp : ‖Regular.pairing g t‖ ≤ η) : ‖Regular.pairing f s‖ ≤ 3*η := by
  have h₁ : ‖Regular.pairing f s - Regular.pairing g t‖ ≤ η+η := by
    rw [Regular.pairing,Regular.pairing,← expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    refine le_trans (b := 𝔼 x, (‖f x - g x‖ + η)) ?_ ?_
    · apply expect_le_expect
      intro x _
      rw [show f x * conj (s x) - g x * conj (t x) =
        (f x-g x)*conj (s x)+g x*conj (s x - t x) by rw [map_sub]; ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hs x))
        ((mul_le_of_le_one_left (norm_nonneg _) (hg x)).trans (ht x))
    · rw [expect_add_distrib,Fintype.expect_const]
      exact add_le_add he le_rfl
  linarith [norm_sub_norm_le (Regular.pairing f s) (Regular.pairing g t)]

theorem uniform_model (hr : 0 < r) (hu : Free u) {ε : ℝ} (he : 0 < ε)
    (L : ℝ≥0) (J : Model d) (hd : d < dim r) :
    ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
      ∀ g : ZMod p → Vec d, J.Polynomial g → ∀ B : J.Space → ℂ,
        (∀ x, ‖B x‖ ≤ 1) → LipschitzWith L B →
        ‖𝔼 x, signal r (u p) x * conj (B (J.project (g x)))‖ ≤ ε := by
  have hη : 0 < ε/3 := by positivity
  obtain ⟨F,Q,hpure,h1,happrox⟩ := pure_approx r hη
  obtain ⟨S,hS⟩ := morphism_cover J L hη
  choose P hP using fun B => mixed_small hr hu hpure J hd B hη
  refine ⟨max Q (S.sup P),?_⟩
  intro p _ hp ht g hg B hb hL
  obtain ⟨A,ha,v,hv⟩ := hS p g hg B hb hL
  have hpa := hP A p hp ((le_sup (f := P) ha).trans (le_of_max_le_right ht)) v
  have herror := happrox p hp (le_of_max_le_left ht) (u p)
  have h := compare_pairing (signal r (u p)) (fun x => F ((model r).project ((u p).rep x)))
    (fun x => B (J.project (g x))) (fun x => A (J.project (v.rep x))) (fun _ => hb _)
    (fun _ => h1 _) herror hv hpa
  exact h.trans (by linarith)

theorem uniform_morphisms (hr : 0 < r) (hu : Free u) :
    MorphismCancel (dim r) (fun p _ => signal r (u p)) := by
  intro M L ε he
  have hs (d : ℕ) (hd : d < dim r) :
      ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], Nat.Prime p → P ≤ p →
        ∀ G : Model d, G.PresentationHeight M →
        ∀ g : ZMod p → Vec d, G.Polynomial g → ∀ F : G.Space → ℂ,
          (∀ x, ‖F x‖ ≤ 1) → LipschitzWith L F →
          ‖𝔼 x, signal r (u p) x * conj (F (G.project (g x)))‖ ≤ ε := by
    choose P hP using fun J : Model d => uniform_model hr hu he L J hd
    refine ⟨(finite_models d M).toFinset.sup P,?_⟩
    intro p _ hp ht G hG
    exact hP G p hp ((le_sup (f := P) ((finite_models d M).mem_toFinset.mpr hG)).trans ht)
  choose P hP using fun i : Fin (dim r) => hs i.val i.isLt
  refine ⟨univ.sup P,?_⟩
  intro p _ hp ht d hd
  exact hP ⟨d,hd⟩ p hp ((le_sup (f := P) (mem_univ _)).trans ht)

#print axioms uniform_morphisms
end Cyclic.Sharp.Obstruction
end
