import OrdersNetworkLiftWords

/-! The correction is indexed by a covering centre and two defect
labels. Only the centres require the weighted-word estimate. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Cube Short Short.Lift
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {n j a b m d Q p e t : ℕ}
namespace LinearLift
variable {B : Balls V} {D : Finset V} {x y : V} {f : H → V}

open Counting
variable [Fintype H]

omit [Module ℚ V] in
lemma Defects.cover (h : Defects B D f) (hd : D.card ≤ 2^n) :
    covered B (fun _ => True) f ((2:ℝ)^n) := by
  refine ⟨?_,D.card,by exact_mod_cast hd,?_⟩
  · rw [num_univ]
    exact div_le_self (size_nonneg H) (one_le_pow₀ (by norm_num))
  intro u
  let E := D.equivFin
  refine ⟨fun i => f u - (E.symm i).val,?_⟩
  intro a b _ _ hab
  obtain ⟨w,hw,hv⟩ := h u b
  refine ⟨E ⟨w,hw⟩,?_⟩
  simp only [Equiv.symm_apply_apply]
  convert B.inv hv using 2
  rw [defect,← hab,sub_add_cancel];abel

omit [Fintype H] in
lemma center (h : Defects B D f) (hs : Stable B) {S : H → Prop}
    {u : H} (ha : 0 < a) (hb : a < 2^j)
    (hw : Weighted f S j 2 (a • u) (a • x)) :
    Near B D (100*(j+1)) (f u - x) := by
  have h₀ := (h.binary hs hb u).sub (h.word hs hw)
  rw [sub_sub_sub_cancel_right,← smul_sub] at h₀
  have hv := h₀.divide hs ha hb.le
  rw [← Nat.cast_smul_eq_nsmul ℚ a,inv_smul_smul₀ (by positivity : (a:ℚ) ≠ 0)] at hv
  exact hv.mono (by omega)

def Correct (B : Balls V) (D : Finset V) (n j : ℕ) (f g T : H → V) : Prop :=
  (∀ i, Uses (110*(j+1)) D (T i)) ∧ (values T).card ≤ 2^(360387*n) ∧
  ∀ i, B.near (110*(j+1)) (f i - g i - T i)

lemma correct {S : H → Prop} (h : Defects B D f) (hs : Stable B)
    (hd : D.card ≤ 2^n) (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (ha : 0 < a) (hap : a < p) (haj : a < 2^j)
    (hdiv : 2 * (((2:ℝ)^n)^360385)^2 < a.divisors.card)
    (hsize : size H ≤ ((2:ℝ)^n)^360385 * num S) :
    ∃ g T, Correct B D n j f g T ∧
      ∀ x y, Balls.relation (fun i => i) f S 9 j (a • defect g x y) := by
  have hh (t : H) : ∃ w, Weighted f S j 2 (a • t) (a • w) := by
    obtain ⟨u,v,rfl,hu,hv⟩ := difference_rep hp hann hap S hsize (by positivity) hdiv t
    obtain ⟨x,hx⟩ := weighted_hit f haj hu
    obtain ⟨y,hy⟩ := weighted_hit f haj hv
    refine ⟨(a:ℚ)⁻¹ • (x-y),?_⟩
    rw [smul_sub,← Nat.cast_smul_eq_nsmul ℚ a ((a:ℚ)⁻¹ • (x-y)),
      smul_inv_smul₀ (by positivity : (a:ℚ) ≠ 0)]
    exact hx.sub hy
  choose C hC using hh
  choose A hA hnear using fun t => center h hs ha haj (hC t)
  let R := univ.filter S
  have hpos : 0 < num S := pos_of_mul_pos_right ((size_pos H).trans_le hsize) (by positivity)
  have hne : R.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp hpos)
  have hcov : ((univ + R).card : ℝ) ≤ ((2:ℝ)^n)^360385 * R.card := (len_card _).trans hsize
  obtain ⟨X,_,hX,hcov'⟩ := ruzsa_covering_add hne hcov
  have hex (x : H) : ∃ g T, Weighted f S j 3 (a • x) (a • g) ∧
      Uses (110*(j+1)) D T ∧ T ∈ X.image A + (D - D) ∧
      B.near (110*(j+1)) (f x - g - T) := by
    obtain ⟨t,ht,y,hy,he⟩ := mem_add.mp (hcov' (mem_univ x))
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hy
    obtain ⟨l,hl,hl'⟩ := h x v
    obtain ⟨r,hr,hr'⟩ := h t u
    refine ⟨C t + (f u-f v),A t + (l-r),?_,?_,?_,?_⟩
    · rw [← he,smul_add,smul_add a (C t)]
      exact (hC t).add (Weighted.single f (mem_filter.mp hu).2 (mem_filter.mp hv).2 haj)
    · exact ((hA t).add ((Uses.mem hl).sub (Uses.mem hr))).mono (by omega)
    · exact add_mem_add (mem_image_of_mem A ht) (sub_mem_sub hl hr)
    · have he' : x + v = t + u := by rw [← he];abel
      have hlr := B.triangle (hnear t) (B.minus hl' hr')
      rw [defect,defect,he'] at hlr
      convert B.mono (show 100*(j+1)+(1+1) ≤ 110*(j+1) by omega) hlr using 2
      abel
  choose g T hg hT hmem he using hex
  refine ⟨g,T,⟨hT,?_,he⟩,weighted_relation g hg⟩
  have hsub : values T ⊆ X.image A + (D-D) := image_subset_iff.mpr (fun i _ => hmem i)
  have hd' : len D ≤ (2:ℝ)^n := by unfold len;exact_mod_cast hd
  have hle := (len_mono hsub).trans ((len_add _ _).trans (mul_le_mul
    ((len_image _ _).trans hX) ((len_sub _ _).trans (mul_le_mul hd' hd' (len_nonneg _)
      (by positivity))) (len_nonneg _) (by positivity)))
  rw [← pow_two,← pow_add,← pow_mul,mul_comm n] at hle
  unfold len at hle
  exact_mod_cast hle

#print axioms correct
end LinearLift
end Cyclic.Orders.Agreement
end
