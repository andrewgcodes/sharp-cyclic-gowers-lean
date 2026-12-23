import OrdersCoefficientsTags
import OrdersOrderedPromotion
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

variable [AddCommGroup V] [AddCommGroup U]

def pointBalls (I : Type) (C : Balls V) : Balls (I → V) where
  near n f := ∀ i, C.near n (f i)
  zero _ _ := C.zero _
  inv h i := C.inv (h i)
  triangle h k i := C.triangle (h i) (k i)
  mono h k i := C.mono h (k i)

theorem liftErr {Q : V → Prop} {R : U → Prop} {F : Row m H V}
    (hf : PrefixErr m n Q F) (hn : n ≤ j)
    (L : V → U) (hL : ∀ x y, L (x-y) = L x - L y)
    (hq : ∀ x, Q x → R (L x)) : PrefixErr m j R (fun p => L (F p)) :=
  PrefixErr.combine hf
    (PrefixErr.zero (H := H) (m := m) (l := 0) (E := fun _ : V => True) trivial)
    hn (fun x _ => L x) (fun _ _ _ _ => hL _ _) (fun x _ h _ => hq x h)

theorem append_small {d e : ℕ} {x : Fin d → ℚ} {y : Fin e → ℚ}
    (hx : Short.SmallVec (2^L) x) (hy : Short.SmallVec (2^K) y) :
    Short.SmallVec (2^(L+K)) (Fin.append x y) := by
  obtain ⟨a,u,ha,ha',hu,he⟩ := hx
  obtain ⟨b,v,hb,hb',hv,hf⟩ := hy
  rw [pow_add]
  refine ⟨a*b, Fin.append (fun i => (b : ℤ) * u i) (fun i => (a : ℤ) * v i),
    Nat.mul_pos ha hb,Nat.mul_le_mul ha' hb',?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm b]
      exact Nat.mul_le_mul (hu i) hb'
    | right i =>
      rw [Fin.append_right,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul ha' (hv i)
  · funext i
    cases i using Fin.addCases with
    | left i =>
      have hi : (a : ℚ) * x i = (u i : ℚ) := congrFun he i
      simp only [Short.rat,Pi.smul_apply,smul_eq_mul,Fin.append_left,Nat.cast_mul,
        Int.cast_mul,Int.cast_natCast,← hi]
      ring
    | right i =>
      have hi : (b : ℚ) * y i = (v i : ℚ) := congrFun hf i
      simp only [Short.rat,Pi.smul_apply,smul_eq_mul,Fin.append_right,Nat.cast_mul,
        Int.cast_mul,Int.cast_natCast,← hi]
      ring

variable [AddCommGroup H]
theorem liftOK {P Q : V → Prop} {P' Q' : U → Prop} {F : Row m H V}
    (hf : PrefixOK m n P Q F) (hn : n ≤ j)
    (L : V → U) (hL : ∀ x y, L (x-y) = L x - L y)
    (hp : ∀ x, P x → P' (L x)) (hq : ∀ x, Q x → Q' (L x)) :
    PrefixOK m j P' Q' (fun p => L (F p)) :=
  PrefixOK.combine hf
    (PrefixOK.zero (H := H) (m := m) (l := 0) (R := fun _ : V => True)
      (E := fun _ : V => True) trivial trivial)
    hn (fun x _ => L x) (fun _ _ _ _ => hL _ _)
      (fun x _ h _ => hp x h) (fun x _ h _ => hq x h)

theorem append_regular {d e : ℕ} {X : H → Fin d → ℚ} {Y : H → Fin e → ℚ}
    (hx : Regular n X) (hy : Regular j Y) :
    Regular (n+j) (fun x => Fin.append (X x) (Y x)) := by
  apply hx.combine hy le_rfl Fin.append
  intro a b c d
  funext i
  cases i using Fin.addCases <;> simp

end Cyclic.Orders.Coefficients
end
