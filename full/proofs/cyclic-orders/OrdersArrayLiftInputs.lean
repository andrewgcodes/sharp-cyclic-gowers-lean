import OrdersArrayLiftConvolution

/-! At any admissible exponent the input polynomial
reads one coefficient variable of the exact remaining
weight. All other coefficients vanish. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
open Finsupp (degree)
variable {l : ℕ}
variable {e : ℕ} {u : Fin e → ℕ}


variable (G : Model d)

theorem component_word
    (P : Vec (dim G m) → Vec (dim G m) → Vec (dim G m))
    (hp : ∀ a, Cyclic.Sharp.Balance.Word (grade G m) (grade G m a) (fun x y => P x y a)) (i : Fin d) :
    PolyWord (grade G m) (G.w i) (fun x y => component G m (P x y) i) := by
  intro t
  by_cases ht : 1 + degree t ≤ G.w i
  · let a : Coeff G.w m 1 := ⟨(i,t),ht⟩
    have he (x y) : coeff t (component G m (P x y) i) = P x y (key G m a) :=
      lookup G m (P x y) a
    have hw := hp (key G m a)
    rw [grade_key] at hw
    refine ⟨fun h => by omega,?_⟩
    simp only [he]
    exact hw
  have he (x y) : coeff t (component G m (P x y) i) = 0 :=
    outside G _ _ _ ht
  exact ⟨fun _ => he,by simp only [he]; exact Cyclic.Sharp.Balance.Word.zero⟩

lemma left_input (i : Fin d) :
    PolyWord (grade G m) (G.w i) (fun x _ => component G m x i) :=
  component_word G (fun x _ => x) Cyclic.Sharp.Balance.Word.fst i

lemma right_input (i : Fin d) :
    PolyWord (grade G m) (G.w i) (fun _ y => component G m y i) :=
  component_word G (fun _ y => y) Cyclic.Sharp.Balance.Word.snd i

#print axioms component_word
#print axioms left_input
#print axioms right_input

end Cyclic.Orders.Joint.ArrayLift
end
