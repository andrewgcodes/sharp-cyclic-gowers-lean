import OrdersMomentsScale

/-! Linear combinations of elementary forms, with integer tensor rows. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Row)
variable {e n d L M : ℕ} {I J H : Type} [Fintype I] [Fintype J] [DecidableEq I]
  [AddCommGroup H]

def pair (w : Row d) (f : Fin d → ℝ) := ∑ j, (w j : ℝ) * f j

def pairHom (f : Fin d → ℝ) : Row d →+ ℝ where
  toFun w := pair w f
  map_zero' := by simp [pair]
  map_add' := by intros; simp [pair,add_mul,sum_add_distrib]

def pairFn (w : Row d) (F : Fin d → H → ℝ) (x : H) := pair w (fun j => F j x)

def expression (p : J → I → ℤ) (u : J → Row d) (F : Fin d → H → ℝ) (x : I → H) :=
  ∑ j, pairFn (u j) F (lin (p j) x)

def series (p : J → I → ℤ) (u : J → Row d) (t : Fin e → I) :=
  ∑ j, symbol (p j) t • u j

def Bounded (p : J → I → ℤ) (u : J → Row d) (n L : ℕ) :=
  (∀ j, Span (axes I) n (p j)) ∧ (∀ j l, |u j l| ≤ (2:ℤ)^L)

omit [Fintype I] [DecidableEq I] in
lemma pair_series (p : J → I → ℤ) (u : J → Row d) (t : Fin e → I) (f : Fin d → ℝ) :
    pair (series p u t) f = ∑ j, ∑ l, (u j l : ℝ) * (symbol (p j) t • f l) := by
  change pairHom f _ = _
  rw [series,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_zsmul]
  change _ • pair _ _ = _
  rw [pair,smul_sum]
  exact sum_congr rfl fun _ _ => by rw [zsmul_eq_mul,zsmul_eq_mul]; ring

omit [DecidableEq I] in
lemma expr_delta {X : Type} [AddCommGroup X] (p : J → I → ℤ)
    (u : J → Row d) (F : Fin d → H → ℝ) (φ : X →+ (I → H)) (t : Fin e → X) (x : X) :
    Propagate.delta (expression p u F ∘ φ) t x =
      ∑ j, ∑ l, (u j l : ℝ) *
        Propagate.delta ((F l ∘ mapLin (p j)) ∘ φ) t x := by
  let G := fun j l y => (u j l : ℝ) * F l (lin (p j) (φ y))
  have he : expression p u F ∘ φ = ∑ j, ∑ l, G j l := by
    ext y
    simp only [expression,Function.comp_apply,pairFn,pair,Finset.sum_apply,G]
  change Propagate.diffHom t x (expression p u F ∘ φ) = _
  rw [he,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_sum]
  apply sum_congr rfl
  intro l _
  change Propagate.delta (G j l) t x = _
  simp only [Propagate.delta,alt,mul_sum,G,Function.comp_apply,show ∀ v : I → H,
    mapLin (p j) v = lin (p j) v from fun _ => rfl]
  exact sum_congr rfl fun _ _ => by rw [zsmul_eq_mul,zsmul_eq_mul]; ring

lemma pair_pol (w : Row d) (F : Fin d → H → ℝ) (h : Fin e → H) :
    pol (pairFn w F) h = pair w (fun j => pol (F j) h) := by
  simp only [pol,pairFn,Propagate.delta,alt,pair,zsmul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Bounded.series_le {p : J → I → ℤ} {u : J → Row d} (hb : Bounded p u n L)
    (t : Fin e → I) (l : Fin d) :
    (series p u t l).natAbs ≤ Fintype.card J * (n^e * 2^L) := by
  rw [series,Finset.sum_apply]
  apply (Int.natAbs_sum_le _ _).trans
  have h (j : J) : ((symbol (p j) t • u j : Row d) l).natAbs ≤ n^e * 2^L := by
    rw [Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Int.natAbs_mul]
    have hu : (u j l).natAbs ≤ 2^L := by
      exact_mod_cast (show ((u j l).natAbs:ℤ) ≤ (2:ℤ)^L by simpa using hb.2 j l)
    exact Nat.mul_le_mul (symbol_le (hb.1 j) t) hu
  simpa using sum_le_sum (s := univ) (fun j _ => h j)

lemma weighted_error {D : Finset (H → ℝ)} {S : Finset H} (u : J → Row d)
    (hu : ∀ j l, |u j l| ≤ (2:ℤ)^L)
    {f g : J → Fin d → ℝ} (h : ∀ j l, N e M D S (f j l - g j l)) :
    N e (Fintype.card J + (d+(L+M))) D S
      ((∑ j, ∑ l, (u j l : ℝ) * f j l) - ∑ j, ∑ l, (u j l : ℝ) * g j l) := by
  rw [← sum_sub_distrib]
  refine N.sum (by simpa using Propagate.le_two (Fintype.card J)) ?_
  intro j _
  rw [← sum_sub_distrib]
  refine N.sum (by simpa using Propagate.le_two d) ?_
  intro l _
  rw [← mul_sub]
  exact (h j l).zsmul (hu j l)

end Reduce
#print axioms Reduce.expr_delta
end Cyclic.Orders.Agreement
end
