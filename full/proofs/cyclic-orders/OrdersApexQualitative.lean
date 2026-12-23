import OrdersApexSharp

/-! A bound on dimension and a finite Lipschitz constant at each
threshold give a finite menu before the prime is chosen. Thus any
normalized theorem, even with a larger dimension exponent, yields
the optimal dimension and the unrestricted segment obstruction. -/
noncomputable section
namespace Cyclic.Orders
open Nil Balance Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s e : ℕ} {b : Bool}

namespace Goal

theorem Budget.menu {δ D B η : ℝ} (h : Budget s δ D B η) (hB : 1 ≤ B) (hη : 0 < η) :
    ∃ S : Finset (Entry s), ∀ (p : ℕ) [NeZero p] (f : ZMod p → ℂ),
      (∀ x, ‖f x‖ ≤ 1) → δ ≤ Gowers.U s f →
      ∃ A ∈ S, ∃ g : Cycle A.model p, η/2 ≤ ‖Regular.correlation f (A.term g)‖ := by
  let I := Fin (⌈D⌉₊+1)
  let T (i : I) := {G : Model i.val // G.step = s-1 ∧ G.PresentationHeight 1}
  let _ : ∀ i, Fintype (T i) := fun i => (Lower.finite_models i.val (s-1) 1).fintype
  choose S hS using fun (i : I) (G : T i) =>
    linear_cover G.val G.property.1 hB (half_pos hη)
  refine ⟨univ.biUnion (fun i => univ.biUnion (S i)),?_⟩
  intro p _ f hf hu
  obtain ⟨d,hd,G,hk,hr,a,ha,F,L,hL,hb,hl,_,he⟩ := h p f hf hu
  obtain ⟨v,rfl⟩ := G.ofVec.surjective a
  let i : I := ⟨d,Nat.lt_succ_of_le (Nat.cast_le.mp (hd.trans (Nat.le_ceil _)))⟩
  have hp : G.PresentationHeight 1 := (G.presentation_iff _).mpr (by simpa using hr.group_height)
  let J : T i := ⟨G,hk,hp⟩
  have hdec : G.Decoder 1 B (fun x => F (G.project x)) := by
    refine ⟨fun _ => hb _,?_⟩
    intro x y
    rw [← dist_eq_norm_sub]
    exact (hl.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right hL (G.dist_nonneg _ _))
  obtain ⟨A,hA,g,hg⟩ := hS i J ((G.linear_iff _).mpr ha) hdec
  refine ⟨A,mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨J,mem_univ _,hA⟩⟩,g,?_⟩
  let t := fun x : ZMod p => F (G.project (G.orbit v x))
  have he' : η ≤ ‖Regular.correlation f t‖ := by
    simp only [← G.ofVec_pow] at he
    exact he
  have hclose : ‖Regular.correlation f t‖ - ‖Regular.correlation f (A.term g)‖ ≤ η/2 :=
    (block_correlation hf).trans (expect_le univ_nonempty (fun x _ => hg x))
  linarith only [he',hclose]

theorem Target.qualitative (h : Target s e b) : Balance.Qualitative s := by
  obtain ⟨C,B,_,hB,H⟩ := h
  apply Weak.qualitative
  intro δ hδ _
  have hη : 0 < (δ/2)^C := by positivity
  have hb : Budget s δ (C*Real.logb 2 (2/δ)^e) (B δ) ((δ/2)^C) := by
    intro p _ f hf hu
    obtain ⟨d,hd,G,hk,hr,a,ha,_,F,L,hL,hb,hl,hw,_,he⟩ := H p δ hδ f hf hu
    exact ⟨d,hd,G,hk,hr,a,ha,F,L,hL,hb,hl,hw,he⟩
  obtain ⟨S,hS⟩ := hb.menu (hB δ) hη
  exact ⟨_,S,0,half_pos hη,fun p _ _ _ => hS p⟩

theorem Normalized.qualitative (h : Normalized s) : Balance.Qualitative s := by
  obtain ⟨_,he⟩ := h
  exact he.qualitative

theorem exact_upper_iff_qualitative (hs : 2 ≤ s) :
    ExactUpper s ↔ Balance.Qualitative s :=
  ⟨Target.qualitative,fun h => (sharp_dimension_of_qualitative hs h).1⟩

end Goal

theorem sharp_dimension_of_normalized (hs : 2 ≤ s) (h : Goal.Normalized s) :
    Goal.SharpDimension s :=
  sharp_dimension_of_qualitative hs h.qualitative

#print axioms Goal.Budget.menu
#print axioms Goal.Target.qualitative
#print axioms Goal.Normalized.qualitative
#print axioms Goal.exact_upper_iff_qualitative
#print axioms sharp_dimension_of_normalized
end Cyclic.Orders
end
