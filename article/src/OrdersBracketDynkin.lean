import OrdersBracketDefs
import OrdersShortLie

/-! Dynkin–Specht–Wever for evaluations in an arbitrary associative
algebra. Testing on linear maps avoids any choice of a free Lie basis. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e s t B C : ℕ} {G : Model d} {H : Model e}
  {W V : Submodule ℚ (VecQ d)} {b : VecQ d →ₗ[ℚ] ℚ}

namespace Dynkin
variable {α A : Type} [Ring A] [_root_.Algebra ℚ A]

inductive Word (α : Type)
  | atom (x : α)
  | pair (u v : Word α)

def Word.size : Word α → ℕ
  | .atom _ => 1
  | .pair u v => u.size + v.size

theorem Word.pos (w : Word α) : 0 < w.size := by
  induction w with
  | atom => exact Nat.one_pos
  | pair _ _ ih _ => exact Nat.add_pos_left ih _

def Word.lie (G : Model d) (p : α → VecQ d) : Word α → VecQ d
  | .atom x => p x
  | .pair u v => G.bracketQ (u.lie G p) (v.lie G p)

def Word.assoc (a : α → A) : Word α → A
  | .atom x => a x
  | .pair u v => u.assoc a * v.assoc a - v.assoc a * u.assoc a

variable (G) (p : α → VecQ d) (a : α → A)

def act (xs : List α) (z : VecQ d) : VecQ d := xs.foldr (fun i y => G.bracketQ (p i) y) z

lemma act_append (xs ys : List α) (z : VecQ d) :
    act G p (xs ++ ys) z = act G p xs (act G p ys z) := List.foldr_append

lemma word_append (xs ys : List α) (hy : ys ≠ []) :
    G.rightWord ((xs ++ ys).map p) = act G p xs (G.rightWord (ys.map p)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,List.map_cons,rightWord_cons _ _ (by simp [hy]),ih]
    rfl

theorem Word.adjoint (w : Word α) (L : A →ₗ[ℚ] VecQ d) (P : VecQ d →ₗ[ℚ] VecQ d)
    (z : VecQ d) (h : ∀ xs : List α, xs.length = w.size →
      L (xs.map a).prod = P (act G p xs z)) :
    L (w.assoc a) = P (G.bracketQ (w.lie G p) z) := by
  induction w generalizing L P z with
  | atom x => simpa [assoc,lie,act] using h [x] rfl
  | pair u v hu hv =>
    have aux (u v : Word α)
        (hu : ∀ (L : A →ₗ[ℚ] VecQ d) (P : VecQ d →ₗ[ℚ] VecQ d) (z : VecQ d),
          (∀ xs : List α, xs.length = u.size → L (xs.map a).prod = P (act G p xs z)) →
            L (u.assoc a) = P (G.bracketQ (u.lie G p) z))
        (hv : ∀ (L : A →ₗ[ℚ] VecQ d) (P : VecQ d →ₗ[ℚ] VecQ d) (z : VecQ d),
          (∀ xs : List α, xs.length = v.size → L (xs.map a).prod = P (act G p xs z)) →
            L (v.assoc a) = P (G.bracketQ (v.lie G p) z))
        (hh : ∀ xs : List α, xs.length = u.size + v.size →
          L (xs.map a).prod = P (act G p xs z)) :
        L (u.assoc a * v.assoc a) =
          P (G.bracketQ (u.lie G p) (G.bracketQ (v.lie G p) z)) := by
      apply hv (L.comp (LinearMap.mulLeft ℚ (u.assoc a))) (P.comp (G.bracketQ (u.lie G p))) z
      intro ys hy
      apply hu (L.comp (LinearMap.mulRight ℚ (ys.map a).prod)) P (act G p ys z)
      intro xs hx
      have he := hh (xs ++ ys) (by simp [hx,hy])
      rw [List.map_append,List.prod_append,act_append] at he
      exact he
    rw [assoc,map_sub,aux u v hu hv h,aux v u hv hu (by rw [Nat.add_comm]; exact h),
      lie,← map_sub,G.bracketQ_jacobi,add_sub_cancel_right]

theorem Word.dynkin (w : Word α) (L : A →ₗ[ℚ] VecQ d) (P : VecQ d →ₗ[ℚ] VecQ d)
    (h : ∀ xs : List α, xs.length = w.size →
      L (xs.map a).prod = P (G.rightWord (xs.map p))) :
    L (w.assoc a) = (w.size : ℚ) • P (w.lie G p) := by
  induction w generalizing L P with
  | atom x => simpa [assoc,lie,size] using h [x] rfl
  | pair u v hu hv =>
    have aux (u v : Word α)
        (hv : ∀ (L : A →ₗ[ℚ] VecQ d) (P : VecQ d →ₗ[ℚ] VecQ d),
          (∀ xs : List α, xs.length = v.size →
            L (xs.map a).prod = P (G.rightWord (xs.map p))) →
            L (v.assoc a) = (v.size : ℚ) • P (v.lie G p))
        (hh : ∀ xs : List α, xs.length = u.size + v.size →
          L (xs.map a).prod = P (G.rightWord (xs.map p))) :
        L (u.assoc a * v.assoc a) =
          (v.size : ℚ) • P (G.bracketQ (u.lie G p) (v.lie G p)) := by
      apply hv (L.comp (LinearMap.mulLeft ℚ (u.assoc a))) (P.comp (G.bracketQ (u.lie G p)))
      intro ys hy
      apply u.adjoint G p a (L.comp (LinearMap.mulRight ℚ (ys.map a).prod)) P
        (G.rightWord (ys.map p))
      intro xs hx
      have he := hh (xs ++ ys) (by simp [hx,hy])
      have hne : ys ≠ [] := by
        rintro rfl
        exact (Nat.ne_of_gt v.pos) hy.symm
      rw [List.map_append,List.prod_append,word_append _ _ _ _ hne] at he
      exact he
    rw [assoc,map_sub,aux u v hv h,aux v u hu (by rw [Nat.add_comm]; exact h),
      G.bracketQ_skew (v.lie G p),map_neg,smul_neg,sub_neg_eq_add,lie,size,Nat.cast_add,
      add_smul,add_comm]

theorem recover (q : A →ₗ[ℚ] VecQ d)
    (h : ∀ xs : List α, xs ≠ [] →
      q (xs.map a).prod = (xs.length : ℚ)⁻¹ • G.rightWord (xs.map p))
    (w : Word α) : q (w.assoc a) = w.lie G p := by
  have hw : (w.size : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt w.pos)
  have hs := w.dynkin G p a q ((w.size : ℚ)⁻¹ • LinearMap.id) (by
    intro xs hx
    have hne : xs ≠ [] := by
      rintro rfl
      exact (Nat.ne_of_gt w.pos) hx.symm
    rw [h xs hne,hx]
    rfl)
  rw [hs,LinearMap.smul_apply,LinearMap.id_apply,smul_inv_smul₀ hw]

#print axioms Word.adjoint
#print axioms Word.dynkin
#print axioms recover
end Dynkin
end Cyclic.Orders.Nil.Model
end
