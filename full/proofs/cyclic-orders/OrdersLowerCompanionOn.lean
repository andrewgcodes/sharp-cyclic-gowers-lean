import OrdersLowerCompanion
import OrdersDenomCompanionScale

/-! Pass to the actual subset, the forward sign convention and a
real-valued bound on the progression side. The image cardinality is
computed after restriction of the scalar label to the subset. -/
noncomputable section
namespace Cyclic.Orders.Companion
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] [Fintype H] {r k K : ℕ} {C : ℝ}

def ExactOn {V : Type} [AddCommGroup V] (k : ℕ) (A : Finset H) (q : ↥A → V) :=
  ∀ (c : Params k H) (h : ∀ w, slot w c ∈ A),
    (∑ w : Word k, ((-1:ℤ)^(k-w.card)) • q ⟨slot w c,h w⟩) = 0

def VectorOn (k : ℕ) (C K : ℝ) (A : Finset H) (q : ↥A → Fin r → ℤ) :=
  (Fintype.card H:ℝ)^(k+1)/K ≤
    ((univ.filter (fun c : Params k H => ∀ w, slot w c ∈ A)).card:ℝ) ∧
  ExactOn k A q ∧
  ∀ (T : Finset H) (hT : T ⊆ A), K ^ (-C) * Fintype.card H ≤ (T.card:ℝ) →
    ((2:ℝ)^(k+3)*k)^((1:ℤ)-k) * Real.logb 2 (2*K)^(k-1) ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range
        (fun (x : ↥T) i => (q ⟨x.val,hT x.property⟩ i:ℚ)))) : ℝ)

def ScalarOn (k : ℕ) (C K : ℝ) (A : Finset H) (q : ↥A → ℤ) :=
  ExactOn k A q ∧
  ∀ (T : Finset H) (hT : T ⊆ A), K ^ (-C) * Fintype.card H ≤ (T.card:ℝ) →
    ∀ (d : ℕ) (g : Fin d → ℝ) (N : ℝ),
      N ≤ (2:ℝ) ^ (Real.logb 2 (2*((univ.image q).card:ℝ)*K) ^ C) →
      (∀ (x : ↥T), ∃ z : Fin d → ℤ, (∀ i, |(z i:ℝ)| ≤ N) ∧
        (q ⟨x.val,hT x.property⟩:ℝ) = ∑ i, (z i:ℝ) * g i) →
      ((2:ℝ)^(k+3)*k)^((1:ℤ)-k) * Real.logb 2 (2*K)^(k-1) ≤ (d:ℝ)

lemma target_eq (hk : 1 ≤ k) :
    ((2:ℝ)^(k+3)*k)^((1:ℤ)-k) * Real.logb 2 (2*(K:ℝ))^(k-1) = rankTarget k K := by
  rw [show (1:ℤ)-k = -((k-1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast,rankTarget,inv_pow]

variable {A : H → Prop}

omit [AddCommGroup H] [Fintype H] in
lemma subdomain_image {V : Type} [DecidableEq V] (q : H → V) (T : Finset H) :
    univ.image (fun x : ↥T => q x.val) = T.image q := by
  ext v
  simp

lemma Exact.restrict {V : Type} [AddCommGroup V] {q : H → V} (h : Exact k A q) :
    ExactOn k (univ.filter A) (fun x => q x.val) := by
  intro c hc
  change forwardAlt (fun w => q (slot w c)) = 0
  rw [forwardAlt_eq,h c (fun w => (mem_filter.mp (hc w)).2),smul_zero]

lemma VectorExample.restrict {q : H → Fin r → ℤ} (h : VectorExample k C K A q)
    (hk : 1 ≤ k) (hK : 0 < K) :
    VectorOn k C K (univ.filter A) (fun x => q x.val) := by
  refine ⟨?_,h.2.1.restrict,?_⟩
  · have hm : univ.filter (fun c : Params k H => ∀ w, slot w c ∈ univ.filter A) =
        univ.filter (inside (d := k) A) := by
      ext c; simp [inside]
    rw [hm,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast (show Fintype.card H^(k+1) ≤ K*(univ.filter (inside (d := k) A)).card from h.1)
  intro T ht hsize
  have hs := h.2.2 T (fun _ h => (mem_filter.mp (ht h)).2) hsize
  have hr : Set.range (fun (x : ↥T) i => (q x.val i : ℚ)) =
      (fun x i => (q x i : ℚ)) '' (T : Set H) := by
    ext v
    exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩,fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩⟩
  rw [target_eq hk,hr]
  exact hs

lemma ScalarExample.restrict {q : H → ℤ} (h : ScalarExample k C K A q) (hk : 1 ≤ k) :
    ScalarOn k C K (univ.filter A) (fun x => q x.val) := by
  refine ⟨h.1.restrict,?_⟩
  intro T ht hsize d g N hN hg
  rw [subdomain_image] at hN
  rw [target_eq hk]
  apply h.2 T (fun _ h => (mem_filter.mp (ht h)).2) hsize d g
    ⌊sideLimit C (((univ.filter A).image q).card) K⌋₊ (Nat.floor_le (by unfold sideLimit; positivity))
  intro x hx
  obtain ⟨z,hz,he⟩ := hg ⟨x,hx⟩
  refine ⟨z,fun i => Nat.le_floor ?_,he⟩
  rw [← int_abs]
  exact (hz i).trans hN

#print axioms VectorExample.restrict
#print axioms ScalarExample.restrict
end Cyclic.Orders.Companion
end
