import OrdersPromoteConcentrate

/-! For each permutation the difference of two reordered arrays
concentrates conditionally at every base. The sum over all orders
vanishes exactly. Scalar stability is used only to bound that center,
so the repaired values themselves require no denominators. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Repair
open Finset Cube Moments
open scoped Classical
set_option autoImplicit false
variable {k D E F : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]
  {η ε : ℝ} (B : Balls V) {r R : Params k H → V}

def reorder (σ : Equiv.Perm (Fin k)) : Steps k H ≃ Steps k H where
  toFun t := t ∘ σ
  invFun t := t ∘ σ.symm
  left_inv := fun t => by ext; simp
  right_inv := fun t => by ext; simp

def permute (σ : Equiv.Perm (Fin k)) : Params k H ≃ Params k H :=
  (reorder σ).prodCongr (Equiv.refl H)

def skew (R : Params k H → V) (σ : Equiv.Perm (Fin k)) (c : Params k H) :=
  R (permute σ c) - R c

lemma permute_grow (σ : Equiv.Perm (Fin k)) (i : Fin k) (c : Params k H) (b : H) :
    permute σ (grow i c b) = grow (σ.symm i) (permute σ c) b := by
  refine Prod.ext ?_ rfl
  funext u
  change c.1 (σ u) + pin i b (σ u) = c.1 (σ u) + pin (σ.symm i) b u
  simp [pin,σ.eq_symm_apply]

lemma permute_tail (σ : Equiv.Perm (Fin k)) (i : Fin k) (c : Params k H) (b : H) :
    permute σ (tail i c b) = tail (σ.symm i) (permute σ c) b := by
  apply Prod.ext
  · funext u
    change Function.update c.1 i b (σ u) = Function.update (c.1 ∘ σ) (σ.symm i) b u
    by_cases h : u = σ.symm i
    · simp [h]
    simp [h,mt (σ.eq_symm_apply).mpr h]
  change c.2 + c.1 i = c.2 + c.1 (σ (σ.symm i))
  rw [σ.apply_symm_apply]

lemma skew_split (hR : AllSplit B D R) (σ : Equiv.Perm (Fin k)) :
    AllSplit B (D+D) (skew R σ) := by
  intro i c b
  convert B.minus (hR (σ.symm i) (permute σ c) b) (hR i c b) using 1
  simp only [defect,skew,permute_grow,permute_tail]
  abel

omit [AddCommGroup H] in
lemma skew_sum (R : Params k H → V) (σ : Equiv.Perm (Fin k))
    (x : H) (t : Steps k H) : (∑ τ : Equiv.Perm (Fin k), skew R σ (reorder τ t,x)) = 0 := by
  simp only [skew,sum_sub_distrib,sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun _ => rfl)

variable [Fintype H]

lemma skew_close (hR : pr (fun c => ¬B.near E (R c - r c)) ≤ ε)
    (σ : Equiv.Perm (Fin k)) (hσ : pr (fun c => ¬B.near D (skew r σ c)) ≤ η) :
    pr (fun c => ¬B.near (E+D+E) (skew R σ c)) ≤ ε+η+ε := by
  have ht := (pr_iso (permute σ) (fun c => ¬B.near E (R c - r c))).le.trans hR
  refine combine ((union_bound _ _).trans (add_le_add ht hσ)) hR ?_
  intro c hu hv
  obtain ⟨h₁,h₂⟩ := not_or.mp hu
  exact not_not.mpr (B.join (B.join (not_not.mp h₁) (not_not.mp h₂)) (B.symm (not_not.mp hv)))

def orders (k : ℕ) := Fintype.card (Equiv.Perm (Fin k))

lemma center_small [Module ℚ V] (hB : Short.Lift.Stable B)
    (R : Params k H → V) (σ : Equiv.Perm (Fin k)) (x : H) (u : V)
    (h : pr (fun t : Steps k H => ¬B.near D (skew R σ (t,x) - u)) ≤ η)
    (hs : (orders k:ℝ)*η < 1) : B.near (orders k * D) u := by
  have hp (τ : Equiv.Perm (Fin k)) :=
    (pr_iso (reorder τ) (fun t => ¬B.near D (skew R σ (t,x) - u))).le.trans h
  obtain ⟨t,ht⟩ := exists_not ((pr_union_bound hp).trans_lt hs)
  push Not at ht
  have hu : B.near (orders k*D) (∑ τ : Equiv.Perm (Fin k), (u - skew R σ (reorder τ t,x))) := by
    rw [orders,← card_univ]
    exact (budget B).sum _ _ (fun τ _ => B.symm (ht τ))
  rw [sum_sub_distrib,skew_sum,sub_zero,sum_const,card_univ] at hu
  have hn : (orders k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  change B.near (orders k*D) (orders k • u) at hu
  have hh := hB (orders k : ℚ)⁻¹ hu
  rw [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hn] at hh
  exact hh

theorem skew_uniform [Module ℚ V] (hB : Short.Lift.Stable B)
    (σ : Equiv.Perm (Fin k)) (hr : AllSplit B D (skew R σ))
    (hσ : pr (fun c => ¬B.near E (skew R σ c)) ≤ η)
    (hs : (orders k:ℝ)*(k*η) < 1) (hv : volume k * (k*η) < 1) (c : Params k H) :
    B.near (splits k D + 2^k*(k*(D+E) + orders k * (k*(D+E)))) (skew R σ c) := by
  have h (x : H) : pr (fun t => ¬B.near (k*(D+E) + orders k * (k*(D+E)))
      (skew R σ (t,x))) ≤ k*η := by
    obtain ⟨u,hu⟩ := row_center B hr hσ x
    have hz := center_small B hB R σ x u hu hs
    refine (pr_mono ?_).trans hu
    intro t hf he
    exact hf (by simpa only [sub_add_cancel] using B.triangle he hz)
  obtain ⟨t,ht⟩ := all_moves
    (P := fun c => B.near (k*(D+E) + orders k * (k*(D+E))) (skew R σ c)) h hv c
  have hh := B.triangle (B.symm (predict_all B hr c t))
    (signed_near B (fun u => skew R σ (move u c t)) ht)
  simpa only [predict,sub_add_cancel] using hh

#print axioms skew_split
#print axioms skew_uniform
end Cyclic.Orders.Agreement.Repair
end
