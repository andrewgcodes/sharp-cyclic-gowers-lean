import OrdersShortExactFourJoin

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

namespace Block
variable (a : Block Λ P ι) (b : Block (image Λ P) Q κ)

namespace Lift
variable {a b} (l : Lift a b)

lemma primal (j : κ) : ‖l.w j‖ ≤ ‖b.b j‖ + ∑ i, ‖a.b i‖ := by
  have he := a.recov _ (l.mem j)
  rw [l.proj] at he
  apply (norm_le_norm_sub_add (l.w j) (b.b j)).trans
  rw [he,add_comm]
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (l.small i j)

lemma dual_est (i : ι) (x : E) :
    |a.c i (l.res x)| ≤ |a.c i x| + ∑ j, |b.c j (P x)| := by
  rw [l.res_eq,map_sub,map_sum]
  refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
  apply sum_le_sum
  intro j _
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (l.small i j)

private lemma tally {f : ι → ℝ} {x y z : ℝ} (hz : 0 ≤ z) (h : x ≤ y + ∑ i, f i)
    (c : ℝ) (hy : y*z ≤ c) (hf : ∀ i, f i*z ≤ c) :
    x*z ≤ ((Fintype.card ι:ℝ)+1)*c := by
  apply (mul_le_mul_of_nonneg_right h hz).trans
  rw [add_mul,sum_mul]
  exact (add_le_add hy (sum_le_sum (s := univ) (fun i _ => hf i))).trans_eq
    (by rw [sum_const,nsmul_eq_mul,card_univ];ring)

lemma budget (ha : Budget a s D R) (hb : Budget b t D R)
    (hc : ∀ x, ‖P x‖ ≤ ‖x‖)
    (ht : ∀ y ∈ t, 0 < y) (hr : ∀ x ∈ s, ∀ y ∈ t, x ≤ R*y) (hd : 1 ≤ D) (hR : 1 ≤ R) :
    Budget l.join (s++t) (((s++t).length+1:ℕ)*D) R := by
  let L := (((s++t).length+1:ℕ):ℝ)
  have hA : (Fintype.card ι:ℝ)+1 ≤ L := by
    simp [L,ha.card]
  have hB : (Fintype.card κ:ℝ)+1 ≤ L := by
    simp [L,hb.card]
  have hL : 1 ≤ L := by unfold L; simp; positivity
  have he : D ≤ L*D := le_mul_of_one_le_left (by positivity) hL
  have he' : L * (D^2*R) ≤ (L*D)^2 * R := by
    rw [mul_pow,← mul_assoc]
    gcongr
    exact le_self_pow₀ hL (by decide)
  have hcross (i : ι) (j : κ) (x : E) :
      |b.c j (P x)| * ‖a.b i‖ ≤ D^2*R*‖x‖ := by
    have h₁ : ∀ y ∈ t, ‖a.b i‖ ≤ D*(R*y) :=
      fun y hy => ha.upper (R*y) (mul_nonneg (by positivity) (ht y hy).le) (fun z hz => hr z hz y hy) i
    have h₂ := hb.lower (‖a.b i‖/(D*R)) (by positivity)
      (fun y hy => (div_le_iff₀ (by positivity : 0 < D*R)).mpr (by linarith [h₁ y hy])) j (P x)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < D*R)] at h₂
    apply h₂.trans
    calc
      _ ≤ D*‖x‖ * (D*R) := by gcongr;exact hc x
      _ = _ := by ring
  refine ⟨by simp [ha.card,hb.card],?_,?_,?_⟩
  · rintro M hM h (i|j)
    · rw [List.forall_mem_append] at h
      exact (ha.mono (by positivity) (by positivity) he).upper M hM h.1 i
    · rw [List.forall_mem_append] at h
      change ‖l.w j‖ ≤ L * D * M
      have hs := tally (by norm_num : (0:ℝ) ≤ 1) (l.primal j) (D*M)
        (by simpa using hb.upper M hM h.2 j) (fun i => by simpa using ha.upper M hM h.1 i)
      rw [mul_one] at hs
      rw [mul_assoc]
      exact hs.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  · intro m hm h
    rw [List.forall_mem_append] at h
    have hl (j : κ) (x : E) : |b.c j (P x)| * m ≤ D*‖x‖ :=
      (hb.lower _ hm h.2 j _).trans (mul_le_mul_of_nonneg_left (hc _) (by positivity))
    rintro (i|j) x
    · have hs := tally hm (l.dual_est i x) _ (ha.lower _ hm h.1 i x) (fun j => hl j x)
      exact hs.trans ((mul_le_mul_of_nonneg_right hB (by positivity)).trans_eq (mul_assoc _ _ _).symm)
    exact (hl j x).trans (mul_le_mul_of_nonneg_right he (by positivity))
  · rintro (i|j) x
    · have hs := tally (norm_nonneg _) (l.dual_est i x) _ (ha.prod i x) (fun j => hcross i j x)
      exact hs.trans (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hB (by positivity)).trans he') (norm_nonneg _))
    change |b.c j (P x)| * ‖l.w j‖ ≤ _
    rw [mul_comm]
    have h₁ : ‖b.b j‖ * |b.c j (P x)| ≤ D^2*R*‖x‖ := by
      rw [mul_comm]
      exact (hb.prod j (P x)).trans (mul_le_mul_of_nonneg_left (hc _) (by positivity))
    have hs := tally (abs_nonneg _) (l.primal j) _ h₁
      (fun i => by rw [mul_comm];exact hcross i j x)
    exact hs.trans (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA (by positivity)).trans he') (norm_nonneg _))

end Lift
end Block
end FlagBasis
end Cyclic.Orders.NearFour.Exact
end
