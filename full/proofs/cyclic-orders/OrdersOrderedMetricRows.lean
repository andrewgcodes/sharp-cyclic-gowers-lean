import OrdersOrderedMetricPreserve
import OrdersOrderedMetricStraighten

/-! Whole rows are the output for the tail. The same tag representative
is used at every free coordinate. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

namespace Resolve
variable [AddCommGroup H] [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]

def onFun (I : Type) (π : U →+ W) : (I → U) →+ (I → W) :=
  ⟨⟨fun f i => π (f i),by funext i; exact map_zero π⟩,fun _ _ => funext fun _ => map_add π _ _⟩

theorem freeBounds (W : Type) [AddCommGroup W] : Bounds (fun _ => fun _ : W => True) :=
  ⟨fun _ => trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial⟩

theorem exactBounds (W : Type) [AddCommGroup W] : Bounds (fun _ => fun v : W => v = 0) := by
  refine ⟨fun _ => rfl,fun h _ => h,?_,?_⟩
  · rintro _ _ _ _ rfl rfl;exact zero_add _
  · rintro _ _ _ _ rfl rfl;exact sub_zero _

theorem jointBounds (r : ℕ) : Bounds (Bottom (H := H) (V := W) r) :=
  ⟨fun _ => Bottom.zero, Bottom.mono, Bottom.add, Bottom.sub⟩

omit [AddCommGroup H] in
theorem endBounds (r : ℕ) : Bounds (BottomErr (H := H) (V := W) r) :=
  ⟨fun _ => BottomErr.zero, BottomErr.mono, BottomErr.add, BottomErr.sub⟩

variable {C : Balls V} {A : ℕ → V → U → Prop}
variable {F : H → Row r H V} {T : H → Row r H U}

theorem endTag (ra : Relation A) (π : U →+ W)
    (ht : ∀ x z, A j (F x z) (T x z))
    (hf : Err 0 r j (C.near j) (fun _ => F))
    (he : ∀ v u, A (2^r*(j+j)) v u → C.near (2^r*(j+j)) v → π u = 0) :
    BottomErr r (8^(r+1)*j) (fun x z => π (T x z)) := by
  obtain ⟨P,k,hk⟩ := err_zero.mp hf
  let a := Function.invFun k
  let S := fun z x => F x z - F (a (k x)) z
  let T' := fun z x => T x z - T (a (k x)) z
  have hS : PrefixErr r (j+j) ((pointBalls H C).near (j+j)) S := by
    have h := liftErr (R := (pointBalls H C).near (j+j)) hk (show j ≤ j+j by omega)
      (fun v x => v x - v (a (k x)))
      (by intro u v;funext x;simp only [Pi.sub_apply];abel)
      (fun _ hh x => C.minus (hh x) (hh _))
    have ha (x) : k (a (k x)) = k x := Function.invFun_eq ⟨x,rfl⟩
    simp only [ha,sub_sub_sub_cancel_right] at h
    exact h
  have hd : D r (1*(2^r*(j+j))) (fun z x => π (T' z x)) :=
    narrow (E := fun _ v => v = 0) (le_refl 1) (bounds (pointBalls H C)) (ra.pi H)
      (onFun H π) (T := T') hS (fun z x => ra.sub (ht _ _) (ht _ _))
      (fun _ _ hu hv => funext fun x => he _ _ (hu x) (hv x))
  have hl : j ≤ 8^(r+1)*j := Nat.le_mul_of_pos_left _ (by positivity)
  let e := Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
  have hi : Function.Injective e := Fin.castLE_injective _
  refine ⟨fun i z => π (T (a (Function.invFun e i)) z),fun x => e (k x),?_⟩
  simp only [Function.leftInverse_invFun hi _,← map_sub]
  apply hd.mono
  rw [one_mul,← two_mul,← mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

theorem tail (ra : Relation A) (π : U →+ W)
    (hf : chain (pointBalls H C) r n (fun z x => F x z))
    (ht : ∀ x z, A n (F x z) (T x z))
    (he : ∀ j, j ≤ 2^r*(6*n) → ∀ v u, A j v u → C.near j v → π u = 0) :
    Ordered.A r (8^r*n) (fun z x => π (T x z)) := by
  have hh := straighten (le_refl 1) (bounds (pointBalls H C)) (freeBounds (H → W))
    (exactBounds (H → W)) (ra.pi H) (onFun H π) (T := fun z x => T x z) hf
    (fun z x => ht _ _) (fun _ => trivial)
    (fun j hj _ _ hu hv => funext fun x => he j hj _ _ (hu x) (hv x))
  rw [one_mul] at hh
  exact hh

variable [Module ℚ V]
theorem split (ra : Relation A) (π : U →+ W) {F : Tab m r H V} {T : Tab m r H U}
    (hf : Table m r n L (C.near n) F)
    (ht : ∀ p x z, A n (F p x z) (T p x z))
    (hs : ∀ p, Regular n (fun x z => π (T p x z)))
    (he : ∀ j, j ≤ 2^r*(2*(2^m*(6*n))) → ∀ v u, A j v u → C.near j v → π u = 0) :
    Ordered.B m r (8^m*(8^(r+1)*n)) (fun p x z => π (T p x z)) := by
  refine straighten (b := 8^(r+1)) (Nat.one_le_pow _ _ (by decide))
    (Cut.bottom_err (H := H) C r) (jointBounds r) (endBounds r)
    ((ra.pi (Fin r → H)).pi H) (onFun H (onFun (Fin r → H) π)) (T := T) hf ht ?_ ?_
  · intro p
    have h1 : n ≤ 8^(r+1)*n := Nat.le_mul_of_pos_left _ (by positivity)
    refine ⟨(hs p).mono h1, (tail ra π (C := C) (hf.base p).2 (ht p) ?_).mono
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ r)))⟩
    intro i hi
    exact he i (hi.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _
      (by positivity : 0 < 2*2^m) |>.trans_eq (mul_assoc _ _ _))))
  · intro i hi v u h1 h2
    refine endTag ra π h1 h2 (he _ ?_)
    rw [← two_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hi)

end Resolve
end Cyclic.Orders.Coefficients
end
