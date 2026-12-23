import OrdersLayersFlagPointed
import OrdersLayersFlagForm

/-! At a simultaneous displacement in the two reconstructed states,
the two choices of the marked slot coincide. Pairing them leaves the
coefficient of the skew at the other, distinct edge indices. -/
noncomputable section
namespace Cyclic.Orders.Flag.Primitive
open Finset NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {r m k : ℕ}

lemma blend_insert (p z : Fin r → Vec m) (i : Fin r) (I : Word r) :
    blend (insert i I) z p = Function.update (blend I z p) i (p i) := by
  funext j
  by_cases he : j = i <;> simp [blend,he]

lemma blend_update (vis act : Vec k →ₗ[ℝ] Vec m) (h : Fin r → Vec k)
    (i : Fin r) (I : Word r) {x : Vec k} {l : Vec m} (hz : vis x = l) (hp : act x = l) :
    blend I (vis ∘ Function.update h i x) (act ∘ Function.update h i x) =
      Function.update (blend I (vis ∘ h) (act ∘ h)) i l := by
  funext j
  by_cases he : j = i <;> simp [blend,he,hz,hp]

theorem edge_update (T : Tensor r m) (vis act : Vec k →ₗ[ℝ] Vec m) (h : Fin r → Vec k)
    (i : Fin r) {x : Vec k} {l : Vec m} (hz : vis x = l) (hp : act x = l) :
    integralSum T (vis ∘ Function.update h i x) (act ∘ Function.update h i x) (act (h i)) =
      ∑ I ∈ (univ.erase i).powerset,
        coeff I.card * T (Function.update (blend I (vis ∘ h) (act ∘ h)) i l) (act (h i)) := by
  rw [integralSum,← powerset_univ,← insert_erase (mem_univ i),
    sum_powerset_insert (notMem_erase _ _),← sum_add_distrib,erase_insert (notMem_erase _ _)]
  apply sum_congr rfl
  intro I hI
  have hi := notMem_of_mem_powerset_of_notMem hI (notMem_erase i univ)
  rw [blend_update vis act h i I hz hp,blend_update vis act h i (insert i I) hz hp,
    blend_insert,Function.update_idem,card_insert_of_notMem hi,← add_mul,coef_pair]

lemma unskew (T : Tensor r m) (z p : Fin r → Vec m) (l : Vec m) :
    integralSum T z p l + (∑ i : Fin r, ∑ I ∈ (univ.erase i).powerset,
      coeff I.card * T (Function.update (blend I z p) i l) (p i)) =
      T z l - ∑ i : Fin r, ∑ I ∈ (univ.erase i).powerset,
        coeff I.card * skew T i l (p i) (blend I z p) := by
  have h := head_cancel (fun I => T (blend I z p) l)
  have h₀ : blend ∅ z p = z := by funext j; simp [blend]
  simp only [blend_insert,h₀] at h
  simp only [integralSum,skew,mul_sub,sum_sub_distrib]
  linarith only [h]

theorem linearPart_skew (T : Tensor r m)
    (hs : ∀ z (σ : Equiv.Perm (Fin r)), T (z ∘ σ) = T z)
    (vis act : Vec k →ₗ[ℝ] Vec m) (h : Fin r → Vec k)
    (x : Vec k) (l : Vec m) (hz : vis x = l) (hp : act x = l) :
    linearPart (polynomial T vis act) h x =
      T (vis ∘ h) l - ∑ i : Fin r, ∑ I ∈ (univ.erase i).powerset,
        coeff I.card * skew T i l (act (h i))
          (fun j => if j ∈ I then act (h j) else vis (h j)) := by
  rw [derivative T hs,hp]
  simp_rw [fun i => edge_update T vis act h i hz hp]
  exact unskew T (vis ∘ h) (act ∘ h) l

#print axioms edge_update
#print axioms linearPart_skew
end Cyclic.Orders.Flag.Primitive
end
