import OrdersFibreNearFourEnergyMax

/-! The maximizing set is dense in the original scale. Averaging over
a difference fibre then transfers all pair differences back into S. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
namespace Energy
open Cube (len len_pos len_nonneg len_mono)
open Fourier (power signal)
variable {G : Type} [AddCommGroup G] [Fintype G]
  {A B C D S T X Y : Finset (Fourier.Char G)}

variable {a n : ℕ} {R : Finset (Fourier.Char G)}
omit [Fintype G] in
lemma plun (hS : S.Nonempty) (hs : len (S+S) ≤ (2:ℝ)^n * len S) (i j : ℕ) :
    len (i • S - j • S) ≤ ((2:ℝ)^n)^(i+j) * len S := by
  have h : len (i • S - j • S) ≤ (len (S+S)/len S)^(i+j)*len S := by
    have h' := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hS S i j
    have h₀ := card_pos.mpr hS
    unfold len
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h' ⊢
    exact_mod_cast h'
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg (len_nonneg _) (len_nonneg _)) ((div_le_iff₀ (len_pos hS)).mpr hs) _)
    (len_nonneg _))

section
omit [Fintype G]
lemma double_bound (hS : S.Nonempty) (hs : len (S+S) ≤ (2:ℝ)^n * len S)
    (hR : R ⊆ S - S) : len (R+R) ≤ ((2:ℝ)^n)^4 * len S := by
  refine le_trans (len_mono ?_) (plun hS hs 2 2)
  rw [two_smul]
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hu
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp (hR hx)
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp (hR hy)
  exact mem_sub.mpr ⟨_,add_mem_add ha hc,_,add_mem_add hb hd,by abel⟩

lemma triple_bound (hS : S.Nonempty) (hs : len (S+S) ≤ (2:ℝ)^n * len S)
    (hA : A ⊆ S - S) : len (S-A) ≤ ((2:ℝ)^n)^3 * len S := by
  refine le_trans (len_mono ?_) (plun hS hs 2 1)
  rw [two_smul,one_smul]
  intro u hu
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp (hA hy)
  exact mem_sub.mpr ⟨_,add_mem_add hx hb,a,ha,by abel⟩

lemma translate (hS : S.Nonempty) (hA : A.Nonempty) :
    ∃ T ⊆ S, len S * len A ≤ len (S-A) * len T ∧
      ∀ x ∈ T, ∀ y ∈ T, ∃ u ∈ A, ∃ v ∈ A, x-y=u-v := by
  let f := fun z : Fourier.Char G × Fourier.Char G => z.1-z.2
  let fibre := fun t => (S ×ˢ A).filter (fun z => f z = t)
  obtain ⟨s,hs⟩ := hS
  obtain ⟨a,ha⟩ := hA
  obtain ⟨z,_,hz⟩ := exists_max_image (S-A) (fun t => (fibre t).card)
    ⟨_,sub_mem_sub hs ha⟩
  have hc := card_le_mul_card_image_of_maps_to
    (show ∀ u ∈ S ×ˢ A, f u ∈ S-A from
      fun _ h => sub_mem_sub (mem_product.mp h).1 (mem_product.mp h).2) (fibre z).card hz
  let T := S.filter (fun x => x-z ∈ A)
  have hT : (fibre z).card ≤ T.card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ h
      obtain ⟨h₀,h₁⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp h₀
      change x-y=z at h₁
      exact mem_filter.mpr ⟨hx,by simpa [← h₁] using hy⟩
    · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
      have h₀ : x-y=z := (mem_filter.mp h).2
      have h₁ : x'-y'=z := (mem_filter.mp h').2
      change x=x' at he
      subst x'
      exact Prod.ext rfl (show y = y' by simpa using h₀.trans h₁.symm)
  refine ⟨T,filter_subset _ _,?_,fun x hx y hy =>
    ⟨x-z,(mem_filter.mp hx).2,y-z,(mem_filter.mp hy).2,by abel⟩⟩
  rw [card_product,Nat.mul_comm (fibre z).card] at hc
  unfold len
  exact_mod_cast hc.trans (Nat.mul_le_mul_left _ hT)
end

lemma transfer_piece (hn : 2 ≤ n) (hS : S.Nonempty) (hs : len (S+S) ≤ (2:ℝ)^n * len S)
    (hR : R ⊆ S-S) (hc : len S ≤ (2:ℝ)^(a*n+1)*len R) :
    ∃ A ⊆ R, Optimal A ∧ ∃ T ⊆ S, S.card ≤ 2^((4*a+17)*n)*T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, ∃ u ∈ A, ∃ v ∈ A, x-y=u-v := by
  have h₀ := len_pos hS
  have hr : R.Nonempty := by
    by_contra! h
    rw [h,show len (∅ : Finset (Fourier.Char G)) = 0 by simp [len],mul_zero] at hc
    exact h₀.not_ge hc
  obtain ⟨A,hA,ho,hsize⟩ := maximize hr
  obtain ⟨T,hT,ht,ht'⟩ := translate hS ho.nonempty
  refine ⟨A,hA,ho,T,hT,?_,ht'⟩
  have ha : len A ≤ ((2:ℝ)^n)^3 * len T := by
    apply le_of_mul_le_mul_left _ h₀
    exact ht.trans ((mul_le_mul_of_nonneg_right (triple_bound hS hs (hA.trans hR))
      (len_nonneg _)).trans_eq (by ring))
  have hd := double_bound hS hs hR
  have hr' := len_nonneg (R+R)
  have hna := len_nonneg A
  have hz : len S ^ 4 ≤ ((2:ℝ)^(a*n+1))^4 *
      ((((2:ℝ)^n)^4 * len S)^3 * (((2:ℝ)^n)^3 * len T)) := by
    apply (pow_le_pow_left₀ h₀.le hc 4).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hsize.trans (mul_le_mul
      (pow_le_pow_left₀ hr' hd 3) ha hna (by positivity))) (by positivity)
  have he : (a*n+1)*4 + n*15 ≤ (4*a+17)*n := by nlinarith
  suffices len S ≤ (2:ℝ)^((4*a+17)*n) * len T by unfold len at this; exact_mod_cast this
  apply le_of_mul_le_mul_right _ (pow_pos h₀ 3)
  rw [← pow_succ']
  refine hz.trans ?_
  calc
    _ = (2:ℝ)^((a*n+1)*4 + n*15) * len T * len S^3 := by
      rw [pow_add _ ((a*n+1)*4) (n*15),pow_mul _ (a*n+1) 4,pow_mul _ n 15]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) he) (len_nonneg _)) (by positivity)

#print axioms transfer_piece
end Energy
end Cyclic.Orders.NearFour
end
