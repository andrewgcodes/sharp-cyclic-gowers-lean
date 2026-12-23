import OrdersShortExactFourPacking

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open scoped Classical BigOperators
set_option autoImplicit false

namespace FlagBasis
open Reduction
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : Submodule ℤ E}
variable {P Q : E →ₗ[ℝ] E} {s t : List ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {D R : ℝ}

def scale (n : ℕ) := ((2:ℝ)*n+1)*2
lemma scale_one (n : ℕ) : 1 ≤ scale n := by
  unfold scale; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Discrete packing gives the successive geometric mean estimate.
We count lifts in the kernel of the block and reduce modulo an integer
larger than its diameter in shortest-vector units. -/
theorem Flag.mean {d : ℝ} (h : Flag Λ P (d::s)) (n : ℕ) (hn : (d::s).length ≤ n) :
    d^(d::s).length ≤ (scale n)^(d::s).length * (d::s).prod := by
  let l := (d::s).length
  have hd := h.positive d (by simp)
  obtain ⟨R,hR,hr⟩ := (d::s).toFinset.exists_max_image id (by simp)
  have hu (y) (hy : y ∈ d::s) : y ≤ R := hr y (List.mem_toFinset.mpr hy)
  have hdR := hu d (by simp)
  have hp := hd.trans_le hdR
  obtain ⟨α,inst,f,hf,he,hc⟩ := h.pack hp hu
  obtain ⟨ι,inst',b,hb⟩ := h.some_block
  have hl : ∀ x ∈ Λ, x ≠ 0 → d ≤ ‖x‖ := by
    cases h with
    | step p _ _ => exact p.minimal
  let m := ⌊2*((l:ℝ)*R)/d⌋₊+1
  have hm : 2*((l:ℝ)*R) < (m:ℝ)*d := by
    rw [← div_lt_iff₀ hd]
    simpa [m] using Nat.lt_floor_add_one (2*((l:ℝ)*R)/d)
  have hm' : (m:ℝ)*d ≤ (2*(n:ℝ)+1)*R := by
    have h₁ := Nat.floor_le (show 0 ≤ 2*((l:ℝ)*R)/d by positivity)
    rw [le_div_iff₀ hd] at h₁
    have h₂ : (l:ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [m]
    rw [Nat.cast_succ]
    linarith only [h₁,hdR,mul_le_mul_of_nonneg_right h₂ hp.le]
  have hj := b.pack_upper hf he hl (show 0 < m by unfold m;omega) hm
  rw [hb] at hj
  have hj' : (Fintype.card α:ℝ) ≤ (m:ℝ)^l := by exact_mod_cast hj
  have hprod : 0 ≤ (d::s).prod := List.prod_nonneg (fun y hy => (h.positive _ hy).le)
  apply le_of_mul_le_mul_right _ (pow_pos hp l)
  change d^l * R^l ≤ (scale n)^l * (d::s).prod * R^l
  calc
    _ ≤ d^l * ((m:ℝ)^l * 2^l * (d::s).prod) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply hc.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj' (by positivity)) hprod
    _ = ((m:ℝ)*d)^l * 2^l * (d::s).prod := by rw [mul_pow];ring
    _ ≤ ((2*(n:ℝ)+1)*R)^l * 2^l * (d::s).prod := by gcongr
    _ = _ := by unfold scale;rw [mul_pow,mul_pow];ring

lemma prod_cap (l : List ℝ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ a) :
    l.prod ≤ a^l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul (h b (by simp)).2 (ih (fun x hx => h x (by simp [hx])))
      (List.prod_nonneg fun x hx => (h x (by simp [hx])).1) ha

/-- On halving a block the maximum length loses at most the square
of the factor in the geometric mean estimate. -/
theorem Flag.maximum (h : Flag Λ P (s++t)) (n : ℕ) (hn : (s++t).length ≤ n)
    (ht : 0 < t.length) (hs : s.length ≤ t.length) (hr : 0 < R)
    (hu : ∀ y ∈ t, y ≤ R) : ∀ y ∈ s++t, y ≤ (scale n)^2*R := by
  obtain ⟨x,hx,he⟩ := (s++t).toFinset.exists_max_image id (by
    exact ⟨t.get ⟨0,ht⟩,List.mem_toFinset.mpr (List.mem_append.mpr (.inr (List.get_mem _ _)))⟩)
  have hm (y) (hy : y ∈ s++t) : y ≤ x := he y (List.mem_toFinset.mpr hy)
  suffices x ≤ (scale n)^2*R from fun y hy => (hm y hy).trans this
  have hx' := List.mem_toFinset.mp hx
  have hp := h.positive x hx'
  have h1 := scale_one n
  rcases List.mem_append.mp hx' with hx|hx
  · obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hx
    rw [List.append_assoc] at h
    obtain ⟨U,V,_,hV,_⟩ := h.split
    let a := x::v
    have hn' : (a ++ t).length ≤ n := by unfold a; simp only [List.length_append] at hn ⊢;omega
    have ha' : a.length ≤ t.length := by unfold a; rw [List.length_append] at hs;omega
    have hp' := hV.mean n hn'
    change x^(a++t).length ≤ (scale n)^(a++t).length * (a++t).prod at hp'
    rw [List.length_append,List.prod_append,pow_add] at hp'
    have ha : a.prod ≤ x^a.length := prod_cap a x hp.le fun y hy =>
      ⟨(hV.positive y (List.mem_append.mpr (.inl hy))).le,
        hm y (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hy))))⟩
    have hb : t.prod ≤ R^t.length := prod_cap t R hr.le fun y hy =>
      ⟨(hV.positive y (List.mem_append.mpr (.inr hy))).le,hu y hy⟩
    by_contra! hlt
    have hpos := List.prod_nonneg (s := t)
      fun y hy => (hV.positive y (List.mem_append.mpr (.inr hy))).le
    apply (not_lt.mpr hp')
    calc
      _ ≤ (scale n)^(2*t.length) * (x^a.length * R^t.length) := by
        apply mul_le_mul (pow_le_pow_right₀ h1 (by omega))
          (mul_le_mul ha hb hpos (by positivity))
          (mul_nonneg (List.prod_nonneg fun y hy =>
            (hV.positive y (List.mem_append.mpr (.inl hy))).le) hpos) (by positivity)
      _ = x^a.length * ((scale n)^2*R)^t.length := by rw [mul_pow,pow_mul];ring
      _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (by positivity) ht.ne') (by positivity)
  · exact (hu x hx).trans (le_mul_of_one_le_left hr.le (one_le_pow₀ h1))

end FlagBasis
end Cyclic.Orders.NearFour.Exact
end
