import OrdersArrayLiftBoxRate

/-! Index every cumulative layer in the ordered model by
the exact set of original letters and sample monomials with
enough remaining weight. No layer depends on the sorting. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {K : ℝ} {X : ℤ × Sample m → Vec d}
open Finsupp (degree)


lemma profile.size (h : profile G.w G.step A n) (hk : 1 ≤ G.step) :
    d ≤ A*n^(G.step-1) := by
  let f : Fin d → Layer G.w 1 := fun a => ⟨a,G.positive a⟩
  have hf : Function.Injective f := fun _ _ he => congrArg Subtype.val he
  simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective f hf).trans (h 1 le_rfl hk)

def layerOrder (G : Model d) (m : ℕ) (hi : 1 ≤ i) :
    Layer (grade G m) i ≃ Coeff G.w m i where
  toFun a := ⟨(order G m a.val).val,by
    have ha : i ≤ weight (order G m a.val) := a.property
    exact (Nat.add_le_add_right ha _).trans_eq (weight_balance _)⟩
  invFun u :=
    let t : Coeff G.w m 1 := ⟨u.val,(Nat.add_le_add_right hi _).trans u.property⟩
    ⟨key G m t,by
      rw [grade_key]
      change i ≤ G.w u.val.1 - degree u.val.2
      exact Nat.le_sub_of_add_le u.property⟩
  left_inv a := by
    apply Subtype.ext
    exact (order G m).symm_apply_apply _
  right_inv u := by
    apply Subtype.ext
    simp only [key,Equiv.apply_symm_apply]

theorem model_profile (h : profile G.w G.step A n) (hn : 1 ≤ n) (hm : m ≤ A*n) :
    profile (grade G m) G.step (layerCost G.step A) n := by
  intro i hi hik
  rw [← Nat.card_eq_fintype_card,Nat.card_congr (layerOrder G m hi)]
  exact h.coeff G.degree hn hm hi hik

#print axioms profile.size
#print axioms layerOrder
#print axioms model_profile

end Cyclic.Orders.Joint.ArrayLift
end
