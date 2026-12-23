import OrdersDenomFlagLower
import OrdersDenomFlagFreeze

/-! Polarize on the full vertex. Each multilinear slot can take its
constant or one of the step vectors. Exactly the permutations meet
all steps, and every other choice gives a proper term. -/
noncomputable section
namespace Cyclic.Orders.Flag.Polar
open Finset
open NearFour (Vec)
open scoped Classical
set_option autoImplicit false
variable {p r m : ℕ}

def orbit (T : Tensor r m) : Tensor r m :=
  ∑ σ : Equiv.Perm (Fin r), MultilinearMap.domDomCongr σ T

lemma orbit_eval (T : Tensor r m) (z : Fin r → Vec m) :
    orbit T z = ∑ σ : Equiv.Perm (Fin r), T (z ∘ σ) := by
  rw [orbit,_root_.sum_apply]
  rfl

lemma orbit_symm (T : Tensor r m) (z : Fin r → Vec m) (σ : Equiv.Perm (Fin r)) :
    orbit T (z ∘ σ) = orbit T z := by
  rw [orbit_eval,orbit_eval]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)

def term (C z : Fin r → Vec m) (i : Fin r) : Option (Fin r) → Vec m
  | none => C i
  | some j => scalar r • z j

def expand (T : Tensor r m) (C z : Fin r → Vec m) (c : Choice r) : Dual m :=
  T fun i => term C z i (c i)

lemma all_choices (T : Tensor r m) (C z : Fin r → Vec m) :
    T (fun i => C i + ∑ j, scalar r • z j) = ∑ c, expand T C z c := by
  have he (i) : C i + ∑ j, scalar r • z j = ∑ j, term C z i j := by
    rw [Fintype.sum_option]; rfl
  simp_rw [he]
  exact T.map_sum (α := fun _ => Option (Fin r)) (term C z)

lemma full_sum (T : Tensor r m) (C z : Fin r → Vec m) :
    ∑ c ∈ full r, expand T C z c = (scalar r)^r • orbit T z := by
  rw [full,sum_image (permChoice_inj.injOn),orbit_eval,smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  have h := T.map_smul_univ (fun _ => scalar r) (z ∘ σ)
  rw [prod_const,card_univ,Fintype.card_fin] at h
  exact h

lemma incomplete (Z : ZMod p → Vec m) (T : Tensor r m) (C : Fin r → Vec m)
    (c : Choice r) (hc : c ∉ full r) :
    Lower (fun h : X p r => expand T C (Z ∘ h) c) := by
  obtain ⟨j,hj⟩ := missing hc
  apply Lower.omit_at j
  intro h y
  apply congrArg T
  funext i
  cases h₁ : c i with
  | none => rfl
  | some k =>
    have hk : k ≠ j := by rintro rfl; exact hj i h₁
    simp only [term,Function.comp_apply,Function.update_of_ne hk]

lemma leading (Z : ZMod p → Vec m) (T : Tensor r m) (C : Fin r → Vec m) :
    Lower (fun h : X p r =>
      T (fun i => C i + ∑ j, scalar r • Z (h j)) - (scalar r)^r • orbit T (Z ∘ h)) := by
  have he (h : X p r) : T (fun i => C i + ∑ j, scalar r • Z (h j)) -
      (scalar r)^r • orbit T (Z ∘ h) =
      ∑ c ∈ univ \ full r, expand T C (Z ∘ h) c := by
    rw [← full_sum T C,sub_eq_iff_eq_add,sum_sdiff (subset_univ _)]
    exact all_choices T C (Z ∘ h)
  simp_rw [he]
  exact Lower.sum _ (fun c h => expand T C (Z ∘ h) c)
    (fun c hc => incomplete Z T C c (mem_sdiff.mp hc).2)

#print axioms orbit_symm
#print axioms leading
end Cyclic.Orders.Flag.Polar
end
