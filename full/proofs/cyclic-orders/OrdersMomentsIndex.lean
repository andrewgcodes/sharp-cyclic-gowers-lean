import OrdersMomentsRows
import OrdersMomentsIsolate

/-! The complete multi-index of a split coefficient. The variables are
the base, the second increment and the k original places (with the
first increment in place i). -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {e k : ℕ} {i : Fin k} {A : Type} [AddCommGroup A]

structure Index (e : ℕ) (i : Fin k) where
  α : Multi k
  b : ℕ
  hα : degree α ≤ e
  hb : b ≤ α i

namespace Index

lemma ext' {x y : Index e i} (h₁ : x.α = y.α) (h₂ : x.b = y.b) : x = y := by
  cases x; cases y; congr

def code (z : Index e i) : (Fin k → Fin (e+1)) × Fin (e+1) :=
  (fun j => ⟨z.α j,Nat.lt_succ_of_le ((degree_at _ _).trans z.hα)⟩,
    ⟨z.b,Nat.lt_succ_of_le (z.hb.trans ((degree_at _ _).trans z.hα))⟩)

lemma code_injective : Function.Injective (code (e := e) (i := i)) := by
  intro x y h
  exact ext' (funext fun j => congrArg Fin.val (congrFun (congrArg Prod.fst h) j))
    (congrArg Fin.val (congrArg Prod.snd h))

instance : Fintype (Index e i) := Fintype.ofInjective code code_injective

lemma card_le : Fintype.card (Index e i) ≤ (e+1)^(k+1) := by
  simpa [Fintype.card_fun,pow_succ] using Fintype.card_le_of_injective
    (code (e := e) (i := i)) code_injective

def profile (z : Index e i) : Option (Option (Fin k)) → ℕ
  | none => e - degree z.α
  | some none => z.b
  | some (some j) => Function.update z.α i (z.α i - z.b) j

lemma profile_total (z : Index e i) : ∑ j, z.profile j = e := by
  rw [Fintype.sum_option,Fintype.sum_option]
  change e - degree z.α + (z.b + degree (Function.update z.α i (z.α i - z.b))) = e
  have := degree_update z.α i (z.α i - z.b)
  have := z.hα
  have := z.hb
  omega

lemma profile_injective : Function.Injective (profile (e := e) (i := i)) := by
  intro x y h
  have he : x.b = y.b := congrFun h (some none)
  refine ext' (funext ?_) he
  intro j
  have hu := congrFun h (some (some j))
  by_cases hj : j = i
  · subst j
    simp only [profile,Function.update_self] at hu
    have := x.hb
    have := y.hb
    omega
  · simpa [profile,hj] using hu

def word (z : Index e i) := Classical.choose (exists_word z.profile z.profile_total)

lemma word_profile (z : Index e i) : multiplicity z.word = z.profile :=
  Classical.choose_spec (exists_word z.profile z.profile_total)

lemma word_injective : Function.Injective (fun z : Index e i => multiplicity z.word) :=
  fun _ _ h => profile_injective (by simpa only [word_profile] using h)

def row (z : Index e i) (p l r : Multi k → A) : A :=
  discrepancy e i p l r z.α z.b

def scale (z : Index e i) := ∏ j, (z.profile j).factorial

lemma scale_dvd (z : Index e i) : z.scale ∣ e.factorial :=
  (Nat.prod_factorial_dvd_factorial_sum univ z.profile).trans
    (dvd_of_eq (congrArg Nat.factorial z.profile_total))

lemma scale_pos (z : Index e i) : 0 < z.scale :=
  prod_pos (fun _ _ => Nat.factorial_pos _)

end Index

#print axioms Index.word_injective
#print axioms Index.scale_dvd
end Cyclic.Orders.Moments
end
