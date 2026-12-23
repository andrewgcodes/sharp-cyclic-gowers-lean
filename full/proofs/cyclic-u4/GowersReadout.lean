import GowersEmpirical

/-! The empirical readout is Lipschitz in two arrays per axis. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Cyclic.Gowers.Glue
set_option autoImplicit false

variable {α β : Type} {τ γ ε J L : ℝ}
variable {p k d m : ℕ} [NeZero p]

namespace Weights
variable [Fintype β] [Nonempty β] (W : Weights α)

omit [Nonempty β] in
theorem eval_vary {x y : α} (s : β → α) {f : β → ℝ} (hf : unit f) (hτ : 0 < τ)
    (h : ∀ j, |W.w x j - W.w y j| ≤ ε) :
    |W.avg τ x s f - W.avg τ y s f| ≤ W.J * ε := by
  rw [avg,avg,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_card_nsmul _ _ ε ?_)
  · simp
  · intro j _
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ratio_bound (W.moment_abs _ hf _) hτ)).trans (h _)

theorem inputs_vary (x : α) (s t : β → α) {f : β → ℝ} (hf : unit f) (hτ : 0 < τ)
    (h : ∀ u j, |W.w (s u) j - W.w (t u) j| ≤ ε) :
    |W.avg τ x s f - W.avg τ x t f| ≤ 2*ε/τ := by
  rw [avg,avg,← sum_sub_distrib]
  simp only [← mul_sub]
  apply W.combine x
  intro j
  apply le_trans (ratio_error (W.moment_abs t hf j) (W.mass_nn s j) hτ)
  apply div_le_div_of_nonneg_right _ hτ.le
  rw [two_mul]
  apply add_le_add
  · rw [moment,moment,← expect_sub_distrib]
    apply le_trans (abs_expect_le _ _)
    refine expect_le univ_nonempty fun u _ => ?_
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf u)).trans (h u j)
  · rw [mass,mass,← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun u _ => h u j)

theorem readout {x y : α} (s t : β → α) {f g : β → ℝ} (hf : unit f) (hτ : 0 < τ)
    (hJ : (W.J:ℝ) ≤ J) (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (ha : ∀ j, |W.w x j - W.w y j| ≤ ε) (hb : ∀ u j, |W.w (s u) j - W.w (t u) j| ≤ ε)
    (hc : ∀ u, |f u - g u| ≤ γ) :
    |W.avg τ x s f - W.avg τ y t g| ≤ J*ε + 2*ε/τ + γ := by
  apply le_trans (abs_sub_le _ (W.avg τ y t f) _)
  apply add_le_add _ (W.avg_compare hτ y t hγ hc)
  apply le_trans (abs_sub_le _ (W.avg τ y s f) _)
  exact add_le_add ((W.eval_vary s hf hτ ha).trans (mul_le_mul_of_nonneg_right hJ hε))
    (W.inputs_vary y s t hf hτ hb)

end Weights

def state (Y : Seeds p k m) (n : ℕ) (ω : Rows k m) (x : X p k) : X p k :=
  fun j => if j.val < n then CyclicSampling.sample (ω j) (Y j) else x j

section
omit [NeZero p]
theorem state_here (Y : Seeds p k m) (i : Fin k) (ω : Rows k m) (x : X p k) :
    state Y i.val ω x = pattern Y i false ω x := by
  funext j
  simp [state,pattern]

theorem state_next (Y : Seeds p k m) (i : Fin k) (ω : Rows k m) (x : X p k) :
    state Y (i.val+1) ω x = pattern Y i true ω x := by
  funext j
  simp only [state,pattern,Fin.lt_def,Fin.ext_iff,Nat.lt_succ_iff,le_iff_lt_or_eq,and_true]

theorem state_update (Y : Seeds p k m) (i : Fin k) (ω : Rows k m) (x : X p k) (v : Sample m) :
    Function.update (state Y i.val ω x) i (point (Y i) v) =
      state Y (i.val+1) (Function.update ω i v.val) x := by
  funext j
  by_cases hj : j = i
  · simp [hj,state,point]
  · have ht : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp [hj,state,ht]

theorem approx_lip {D : DistFn p k → Prop} {P : Fin k → Panel p k}
    (hp : ∀ i, Panel.Good D J L (P i)) (Y : Seeds p k m) (hm : 0 < m)
    (hτ : 0 < τ) (hJ : 1 ≤ J) (hL : 0 ≤ L) {F : X p k → ℝ} (hf : unit F)
    (x y : X p k) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i b ω, (P i).ρ (pattern Y i b ω x) (pattern Y i b ω y) ≤ r)
    (l : List (Fin k)) (n : ℕ) (hn : n+l.length = k)
    (hl : l.map Fin.val = List.range' n l.length) (ω : Rows k m) :
    |approx P τ Y l F (state Y n ω x) - approx P τ Y l F (state Y n ω y)| ≤
    l.length * (J*L + 2*L/τ) * r := by
  let _ := sample_nonempty hm
  induction l generalizing n ω with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hn
    subst n
    have he : state Y k ω x = state Y k ω y := by funext j; simp [state,j.isLt]
    rw [he]
    simp
  | cons i l ih =>
    simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at hl
    obtain ⟨rfl,hl⟩ := hl
    let s := fun (z : X p k) (v : Sample m) => Function.update (state Y i.val ω z) i (point (Y i) v)
    let G := approx P τ Y l F
    have hab (b : Bool) (v : Rows k m) (j : Fin (P i).W.J) :
        |(P i).W.w (pattern Y i b v x) j - (P i).W.w (pattern Y i b v y) j| ≤ L*r :=
      ((hp i).lip _ _ _).trans (mul_le_mul_of_nonneg_left (h i b v) hL)
    have ha (j : Fin (P i).W.J) :
        |(P i).W.w (state Y i.val ω x) j - (P i).W.w (state Y i.val ω y) j| ≤ L*r := by
      rw [state_here,state_here]
      exact hab _ _ _
    have hb (v : Sample m) (j : Fin (P i).W.J) :
        |(P i).W.w (s x v) j - (P i).W.w (s y v) j| ≤ L*r := by
      unfold s
      rw [state_update,state_update,state_next,state_next]
      exact hab _ _ _
    have hc (v : Sample m) : |G (s x v) - G (s y v)| ≤ l.length * (J*L + 2*L/τ) * r := by
      unfold s
      rw [state_update,state_update]
      exact ih (i.val+1) (by simp only [List.length_cons] at hn; omega) hl _
    have hF : unit (G ∘ s x) := fun _ => approx_unit P hτ Y l hf _
    apply le_trans ((P i).W.readout (s x) (s y) (g := G ∘ s y) hF hτ (hp i).count
      (by positivity) (by positivity) ha hb hc)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem array_lip {D : DistFn p k → Prop} {P : Fin k → Panel p k}
    (hp : ∀ i, Panel.Good D J L (P i)) (Y : Seeds p k m) (hm : 0 < m)
    (hk : k ≤ 3) (hτ : 0 < τ) (hJ : 1 ≤ J) (hL : 0 ≤ L) {F : X p k → ℝ} (hf : unit F) :
    ArrayBound (fun i => (P i).ρ) Y (approx P τ Y (List.finRange k) F)
      (3*(J*L + 2*L/τ)) := by
  intro x y r hr h
  have hl : (List.finRange k).map Fin.val = List.range' 0 (List.finRange k).length := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  have he := approx_lip hp Y hm hτ hJ hL hf x y r hr h (List.finRange k) 0 (by simp)
    hl (fun _ => ∅)
  have hz (x : X p k) : state Y 0 (fun _ => ∅) x = x := by funext j; simp [state]
  rw [hz,hz,List.length_finRange] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hk) (by positivity)) hr)

end
#print axioms array_lip
end Cyclic.Gowers.Glue
