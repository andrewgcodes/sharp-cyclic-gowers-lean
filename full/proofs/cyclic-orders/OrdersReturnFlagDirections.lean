import GowersDirection

/-! The directional Cauchy estimate in the forward-difference convention.
A single fresh direction identifies the full mean as a nonnegative real,
so the final real part survives averaging over any frozen parameters. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Removal
variable {p r m : ℕ}

variable {K H : Type} [AddCommGroup K] [Fintype K] [AddCommGroup H] [Fintype H]

lemma direction_real (hr : 1 ≤ r) (d : Fin r → K →+ H) (f : H → ℂ) :
    ‖𝔼 h : Fin r → K, 𝔼 x, cube (fun _ => f) (fun i => d i (h i)) x‖ =
    (𝔼 h : Fin r → K, 𝔼 x, cube (fun _ => f) (fun i => d i (h i)) x).re := by
  let j : Fin r := ⟨0,hr⟩
  let s := (univ : Finset (Fin r)).erase j
  let G := fun h => 𝔼 x, boxDiff d univ f h x
  have he : (𝔼 h, G h) = ↑(𝔼 h, 𝔼 x, ‖𝔼 t, boxDiff d s f h (x+d j t)‖ ^ 2) := by
    rw [← expect_update j G,Complex.ofReal_expect]
    refine expect_congr rfl fun h _ => ?_
    have hh : univ = insert j s := (insert_erase (mem_univ _)).symm
    have hb (t : K) : G (Function.update h j t) =
        𝔼 x, delta (d j t) (boxDiff d s f h) x := by
      apply expect_congr rfl
      intro x _
      rw [← boxDiff_update d (show j ∉ s from notMem_erase _ _) f h x t,← hh]
    simp only [hb]
    exact direction_sq _ _
  have h₀ : 0 ≤ 𝔼 h, 𝔼 x, ‖𝔼 t, boxDiff d s f h (x+d j t)‖ ^ 2 :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  have hf : ‖𝔼 h, G h‖ = (𝔼 h, G h).re := by
    rw [he,Complex.norm_real,Real.norm_of_nonneg h₀,Complex.ofReal_re]
  simpa only [G,boxDiff,powerset_univ,cube,vertex] using hf

lemma twist_parity (r i : ℕ) (hi : i ≤ r) (z : ℂ) :
    twist i (twist r z) = twist (r-i) z := by
  unfold twist
  split_ifs <;> first | omega | simp

lemma twist_prod {ι : Type} (r : ℕ) (s : Finset ι) (f : ι → ℂ) :
    twist r (∏ i ∈ s, f i) = ∏ i ∈ s, twist r (f i) := by
  unfold twist
  split_ifs <;> simp

omit [AddCommGroup H] in
lemma twist_avg (r : ℕ) (f : H → ℂ) :
    ‖𝔼 x, twist r (f x)‖ = ‖𝔼 x, f x‖ := by
  unfold twist
  by_cases h : r%2=0
  · simp [h]
  · simp only [if_neg h,← conj_expect,Complex.norm_conj]

lemma forward (hr : 1 ≤ r) (d : Fin r → K →+ H) (f : H → ℂ) (g : Fin r → H → ℂ)
    (hb : ∀ i x, ‖g i x‖ ≤ 1) (hg : ∀ i x t, g i (x+d i t) = g i x) :
    ‖𝔼 x, f x * ∏ i, g i x‖ ^ (2^r) ≤
      (𝔼 h : Fin r → K, 𝔼 x, ∏ w : Finset (Fin r),
        twist (r-w.card) (f (x + ∑ i ∈ w, d i (h i)))).re := by
  rw [← twist_avg r (fun x => f x * ∏ i, g i x)]
  simp only [twist_mul,twist_prod]
  refine (directions d (fun x => twist r (f x)) (fun i x => twist r (g i x))
    (fun i x => by rw [norm_twist]; exact hb i x) (fun i x t => congrArg _ (hg i x t))).trans_eq ?_
  rw [direction_real hr]
  refine congrArg Complex.re (expect_congr rfl fun h _ => expect_congr rfl fun x _ =>
    prod_congr rfl fun w _ => ?_)
  exact twist_parity _ _ (by simpa only [Fintype.card_fin] using card_le_univ w) _

#print axioms forward
end Removal
end Cyclic.Orders.Flag
end
