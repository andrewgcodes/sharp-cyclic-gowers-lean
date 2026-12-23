import OrdersBracketCost

noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

namespace Tensor
variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    {F P : List (VecQ d) → X}

theorem Cost.merge (h : Cost s F B) (h' : Cost (s+1) P C)
    (he : ∀ xs : List (VecQ d), xs.length = s → F xs = P xs) :
    Cost s P (B+C) := by
  obtain ⟨ι,ii,r,u,v,hi,hf⟩ := h
  obtain ⟨κ,kk,a,l,w,hk,hg⟩ := h'
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim r a,Sum.elim u l,
    Sum.elim (fun i => if r i = s then v i else 0) (fun j => if a j = s then 0 else w j),
    by rw [Fintype.card_sum]; exact Nat.add_le_add hi hk,fun xs hx => ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  rcases hx.eq_or_lt with hxs|hxs
  · rw [← he _ hxs.symm,hf _ hx]
    convert (add_zero (∑ i, coeff (r i) (u i) xs • v i)).symm using 2
    · refine sum_congr rfl (fun i _ => ?_)
      by_cases h : r i = s
      · simp [coeff,h]
      · simp [coeff,h,hxs.symm,Ne.symm h]
    · refine sum_eq_zero (fun j _ => ?_)
      by_cases h : a j = s
      · simp [coeff,h]
      · simp [coeff,h,hxs.symm,Ne.symm h]
  rw [hg xs hxs]
  have h₀ : ∑ i, coeff (r i) (u i) xs • (if r i = s then v i else 0) = 0 := by
    refine sum_eq_zero (fun i _ => ?_)
    by_cases h : r i = s <;> simp [coeff,h,hxs.ne']
  rw [h₀,zero_add]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases h : a j = s <;> simp [coeff,h,hxs.ne']

def unary (f : VecQ d →ₗ[ℚ] X) : List (VecQ d) → X
  | [x] => f x
  | _ => 0

theorem cost_unary [Module.Finite ℚ X] (f : VecQ d →ₗ[ℚ] X) : Cost 1 (unary f) (finrank ℚ X) := by
  let b := finBasis ℚ X
  refine ⟨Fin (finrank ℚ X),inferInstance,fun _ => 1,fun i _ => (b.coord i).comp f,b,
    (Fintype.card_fin _).le,fun xs hx => ?_⟩
  match xs with
  | [] => simp at hx
  | [x] =>
    simp only [unary,coeff,List.length_cons,List.length_nil,↓reduceIte,eval_cons,
      eval_nil,mul_one,LinearMap.comp_apply]
    exact (b.sum_repr (f x)).symm
  | _ :: _ :: _ => simp [unary,coeff]

theorem Cost.complete [Module.Finite ℚ X] (h : Cost 2 F B) (f : VecQ d →ₗ[ℚ] X)
    (he : ∀ x, F [x] = f x) : Cost 1 F (finrank ℚ X+B) := by
  apply (cost_unary f).merge h
  rintro (_|⟨x,_|⟨y,ys⟩⟩) hx
  · simp at hx
  · exact (he x).symm
  · simp at hx

def prepend (a : VecQ d →ₗ[ℚ] ℚ) (u : Factors d) : Factors d
  | 0 => a
  | i+1 => u i

theorem coeff_prepend (a : VecQ d →ₗ[ℚ] ℚ) (u : Factors d) (r : ℕ)
    (x : VecQ d) (xs : List (VecQ d)) :
    coeff (r+1) (prepend a u) (x :: xs) = a x * coeff r u xs := by
  by_cases h : xs.length = r <;> simp [coeff,eval_cons,prepend,h]

theorem Cost.cons (h : Cost s F B) (L : X →ₗ[ℚ] VecQ d →ₗ[ℚ] ℚ)
    {Q : List (VecQ d) → ℚ}
    (he : ∀ x xs, s ≤ xs.length → Q (x :: xs) = L (F xs) x) :
    Cost (s+1) Q B := by
  obtain ⟨ι,ii,r,u,v,hi,hf⟩ := h
  refine ⟨ι,ii,fun i => r i+1,fun i => prepend (L (v i)) (u i),fun _ => 1,
    hi,fun xs hx => ?_⟩
  cases xs with
  | nil => simp at hx
  | cons x xs =>
    have hs := Nat.le_of_succ_le_succ hx
    rw [he x xs hs,hf _ hs,map_sum,LinearMap.sum_apply]
    simp only [coeff_prepend,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_one]
    exact sum_congr rfl fun _ _ => mul_comm _ _

theorem cost_pi {ι : Type} [Fintype ι] {B : ι → ℕ} {F : ι → List (VecQ d) → ℚ}
    (h : ∀ i, Cost s (F i) (B i)) :
    Cost s (fun xs i => F i xs) (∑ i, B i) := by
  unfold Cost at h
  choose κ kk r u v hκ he using h
  refine ⟨Σ i, κ i,inferInstance,fun i => r i.1 i.2,fun i => u i.1 i.2,
    fun i => Pi.single i.1 (v i.1 i.2),?_,fun xs hx => ?_⟩
  · rw [Fintype.card_sigma]
    exact sum_le_sum (fun i _ => hκ i)
  rw [Fintype.sum_sigma]
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  rw [sum_eq_single i]
  · simpa only [↓reduceIte] using he i xs hx
  · intro j _ hji
    simp [hji.symm]
  · simp

theorem factor_on (U : Submodule ℚ X) (f : X →ₗ[ℚ] Y)
    {Z : Type} [AddCommGroup Z] [Module ℚ Z] (g : X →ₗ[ℚ] Z)
    (hk : ∀ x ∈ U, f x = 0 → g x = 0) :
    ∃ L : Y →ₗ[ℚ] Z, ∀ x ∈ U, L (f x) = g x := by
  obtain ⟨L,hL⟩ := factor (f.domRestrict U) (g.domRestrict U)
    (fun x hx => hk x x.property hx)
  exact ⟨L,fun x hx => hL ⟨x,hx⟩⟩

theorem separating {Z : Submodule ℚ (VecQ d)} (hd : finrank ℚ Z ≤ 1) :
    ∃ c : VecQ d →ₗ[ℚ] ℚ, ∀ x ∈ Z, c x = 0 → x = 0 := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp hd
  by_cases h : (v : VecQ d) = 0
  · refine ⟨0,fun x hx _ => ?_⟩
    obtain ⟨t,ht⟩ := hv ⟨x,hx⟩
    simpa [h] using congrArg Subtype.val ht.symm
  obtain ⟨i,hi⟩ : ∃ i, (v : VecQ d) i ≠ 0 := Function.ne_iff.mp h
  refine ⟨LinearMap.proj i,fun x hx h₀ => ?_⟩
  obtain ⟨t,ht⟩ := hv ⟨x,hx⟩
  have hx' : x = t • (v : VecQ d) := congrArg Subtype.val ht.symm
  change x i = 0 at h₀
  rw [hx', Pi.smul_apply, smul_eq_mul] at h₀
  rw [hx',(mul_eq_zero.mp h₀).resolve_right hi,zero_smul]

#print axioms Cost.merge
#print axioms Cost.complete
#print axioms Cost.cons
#print axioms cost_pi
#print axioms separating
end Tensor
end Cyclic.Orders.Nil.Model
end
