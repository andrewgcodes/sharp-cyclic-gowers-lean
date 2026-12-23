import OrdersMomentsDiagonal

/-! The exact lower-order corollary homogenizes every member of the list.
Separate exact calls do not enlarge the common exceptional set. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

open Propagate
namespace Reduce
variable {k e n L M a b : ℕ} {H : Type} [AddCommGroup H] {F D : Finset (H → ℝ)}

def errorBits (e M : ℕ) := (2^e * Moments.expansionCost e + M) + (e+M) + M + 2

lemma error_rate (e : ℕ) {g : ℕ → ℕ} (h : Rate g) :
    Rate (fun L => errorBits e (g L)) :=
  ((((Rate.const _).add h).add ((Rate.const _).add h)).add h).add (.const _)

lemma missing_base {f : H → ℝ} (hc : Controls e L M F D) (hf : f ∈ F)
    (c : Params e H) (hL : (e+1)*(e+1) ≤ 2^L) :
    N (e-1) M D (points c) (pol f c.1 - delta f c.1 c.2) := by
  have ht := hc _ hf (Fin.cons c.2 c.1,0) (points c)
    (fun w => (points_cons_span c w).mono ((Nat.le_mul_of_pos_right _ (Nat.succ_pos e)).trans hL))
  change N _ _ _ _ (delta f (Fin.cons c.2 c.1) 0) at ht
  rw [delta_cons,zero_add] at ht
  exact ht

def defect (e : ℕ) (f : H → ℝ) := diag e f - coeff e • f

lemma defect_good {f : H → ℝ} (hc : Controls e L M F D) (hf : f ∈ F) (c : Params e H)
    (hL : (e+1)*(e+1) ≤ 2^L) :
    Good (e-1) (errorBits e M + (coeff e).natAbs) D (defect e f) c := by
  have h₁ := diag_at_base hc hf c hL
  have h₂ := allowance_out
    (diag_origin _ (hc.local_polar hf (fun i => Span.atom (mem_points_step c i)) hL))
    (le_two _)
  have ht := missing_base hc hf c hL
  have h₃ : N (e-1) ((coeff e).natAbs+M) D (points c) (coeff e •
      (pol f c.1 - delta f c.1 c.2)) := by
    have hh : |coeff e| ≤ (2:ℤ)^(coeff e).natAbs := by
      simpa using (show ((coeff e).natAbs:ℤ) ≤ (2:ℤ)^(coeff e).natAbs by
        exact_mod_cast le_two _)
    rw [zsmul_eq_mul]
    exact ht.zsmul hh
  let B := (2^e * Moments.expansionCost e + M) + (e+M) + M + (coeff e).natAbs
  have h₁' := h₁.mono (show e+M ≤ B by unfold B; omega)
  have h₂' := h₂.mono (show 2^e * Moments.expansionCost e + M ≤ B by unfold B;omega)
  have h₃' := h₃.mono (show (coeff e).natAbs+M ≤ B+1 by unfold B;omega)
  have hh := (h₂'.sub h₁').add h₃'
  change N _ _ _ _ (diffHom c.1 c.2 (defect e f))
  rw [defect,map_sub,map_zsmul]
  have he : diffHom c.1 c.2 (diag e f) - coeff e • diffHom c.1 c.2 f =
      (delta (diag e f) c.1 0 - coeff e • pol f c.1 -
        (delta (diag e f) c.1 0 - delta (diag e f) c.1 c.2)) +
      coeff e • (pol f c.1 - delta f c.1 c.2) := by
    simp only [diffHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk,smul_sub]
    abel
  rw [he]
  exact hh.mono (by unfold B errorBits; omega)

theorem homogenize (e a b : ℕ) (he : 1 ≤ e) (hprev : Exact (e-1) a b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)],
      P ≤ p → ∀ {F : Finset (Domain p a b → ℝ)}, Dict e L F →
      ∃ D, Dict (e-1) (L^C) D ∧ ∀ f ∈ F, ∀ x, N (e-1) (L^C) D {x} (defect e f x) := by
  obtain ⟨r,hr,hh⟩ := hierarchy e he
  obtain ⟨c,hc,hx⟩ := hprev
  let l := fun L : ℕ => L + (e+1)*(e+1)
  let m := fun L => errorBits e (l L ^ r) + (coeff e).natAbs
  have ht : Rate m := (error_rate e ((Rate.self.add (.const _)).pow r)).add (.const _)
  obtain ⟨C,hC,hbound⟩ := (Rate.self.mul (ht.pow c)).add (ht.pow c)
  refine ⟨C,hC,?_⟩
  intro L hL
  have hs : L ≤ l L := Nat.le_add_right _ _
  have h₁ : l L ≤ l L ^ r := le_pow hr
  have h₂ : l L ^ r ≤ m L := by unfold m errorBits; omega
  obtain ⟨P,hP⟩ := hx (m L) (hL.trans (hs.trans (h₁.trans h₂)))
  refine ⟨P,?_⟩
  intro p _ hp F hF
  obtain ⟨D,hD,hd⟩ := hh (hL.trans hs) (hF.mono hs)
  have hg (f : ↥F) (q : Params (e-1+1) (Domain p a b)) :
      Good (e-1) (m L) D (defect e f.val) q := by
    have hh₁ := defect_good hd f.property
    revert q
    rw [Nat.sub_add_cancel he]
    intro q
    exact hh₁ q ((Nat.le_add_left _ _).trans (le_two _))
  choose J hJ hf using fun f : ↥F => hP hp (hD.mono h₂) _ (hg f)
  have h₃ := hbound L hL
  dsimp only at h₃
  refine ⟨univ.biUnion J,⟨?_,?_⟩,?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : ↥F, (m L)^c := sum_le_sum fun i _ => (hJ i).1
      _ = F.card * (m L)^c := by simp
      _ ≤ _ := (Nat.mul_le_mul_right _ hF.1).trans (by omega)
  · intro f h
    obtain ⟨i,_,h⟩ := mem_biUnion.mp h
    exact ((hJ i).2 _ h).mono (by omega)
  · intro f h x
    exact (hf ⟨f,h⟩ x).weaken le_rfl (by omega)
      (subset_biUnion_of_mem J (mem_univ _)) (Subset.refl _)

end Reduce
#print axioms Reduce.homogenize
end Cyclic.Orders.Agreement
end
