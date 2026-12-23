import OrdersOrderedMetricBudget
import OrdersCoefficientsRoute

/-! Projection through a prefix. Subtracting at one representative per
tag leaves a difference of two suffix errors. No absolute bound is ever
needed for a prototype. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

namespace Resolve
variable [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]
variable {A : ℕ → V → U → Prop} {Z : ℕ → V → Prop} {E : ℕ → W → Prop}

structure Relation (A : ℕ → V → U → Prop) : Prop where
  mono : ∀ {n j x y}, A n x y → n ≤ j → A j x y
  add : ∀ {n j x y a b}, A n x y → A j a b → A (n+j) (x+a) (y+b)
  sub : ∀ {n j x y a b}, A n x y → A j a b → A (n+j) (x-a) (y-b)

theorem Relation.pi (h : Relation A) (I : Type) :
    Relation (fun k (x : I → V) (y : I → U) => ∀ i, A k (x i) (y i)) :=
  ⟨fun hx l i => h.mono (hx i) l,fun hx hy i => h.add (hx i) (hy i),
    fun hx hy i => h.sub (hx i) (hy i)⟩

theorem narrow [Nonempty H] {b : ℕ} (hb : 1 ≤ b) (az : Bounds Z)
    (ra : Relation A) (π : U →+ W) {F : Row m H V} {T : Row m H U}
    (hf : PrefixErr m n (Z n) F) (ht : ∀ p, A n (F p) (T p))
    (h : ∀ v u, A (2^m*n) v u → Z (2^m*n) v → E (b*(2^m*n)) (π u)) :
    PrefixErr m (b*(2^m*n)) (E (b*(2^m*n))) (fun p => π (T p)) := by
  induction m generalizing n with
  | zero =>
    simp only [pow_zero,one_mul] at h ⊢
    exact h _ _ (ht _) hf
  | succ m ih =>
    obtain ⟨P,hp⟩ := hf
    choose k hk using hp
    let w := Function.invFun k
    let J := b * (2^(m+1)*n)
    have hj : n ≤ J := (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^(m+1))).trans
      (Nat.le_mul_of_pos_left _ hb)
    let e := Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
    have hi : Function.Injective e := Fin.castLE_injective _
    refine ⟨fun i p => π (T (Fin.cons (w (Function.invFun e i)) p)),fun t =>
      ⟨e (k t),?_⟩⟩
    simp only [Function.leftInverse_invFun hi _]
    have h0 := (Cut.errors az m).sub (hk t) (hk (w (k t)))
    rw [show k (w (k t)) = k t from Function.invFun_eq ⟨t,rfl⟩,sub_sub_sub_cancel_right] at h0
    have hr (p : Fin m → H) :
        A (n+n) ((slice F t - slice F (w (k t))) p) ((slice T t - slice T (w (k t))) p) :=
      ra.sub (ht _) (ht _)
    rw [show 2^(m+1)*n = 2^m*(n+n) by ring] at h ⊢
    have hh := ih h0 hr h
    simp only [Pi.sub_apply,map_sub] at hh
    exact hh

variable [AddCommGroup H]

theorem centered {R : ℕ → W → Prop} (hr : Bounds R) (he : Bounds E)
    (k : H → H → Ordered.Idx n) (Y : H → W)
    (hs : ∀ t, R j (Y t))
    (hd : ∀ a b c d, k a b = k c d → E l (Cube.defect Y a b-Cube.defect Y c d))
    (hn : n ≤ K) (hj : j+j+j ≤ K) (hl : l ≤ K) :
    ∃ P : Ordered.Idx K → W, (∀ i, R K (P i)) ∧ ∀ a b, ∃ i, E K (Cube.defect Y a b - P i) := by
  let e := Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  let f := fun z : H × H => e (k z.1 z.2)
  let w := Function.invFun f
  refine ⟨fun i => Cube.defect Y (w i).1 (w i).2,
    fun i => hr.mono (hr.sub (hr.add (hs _) (hs _)) (hs _)) hj,
    fun a b => ⟨f (a,b),he.mono (hd _ _ _ _ ?_) hl⟩⟩
  exact Fin.castLE_injective _ (show f (a,b) = f (w (f (a,b))) from
    (Function.invFun_eq ⟨(a,b),rfl⟩).symm)

theorem matched {X : H → V} {Y : H → U} (ra : Relation A)
    (h : ∀ t, A n (X t) (Y t)) (a b c d : H) :
    A (6*n) (Cube.defect X a b-Cube.defect X c d) (Cube.defect Y a b-Cube.defect Y c d) := by
  rw [show 6*n = (n+n+n)+(n+n+n) by omega]
  exact ra.sub (ra.sub (ra.add (h a) (h b)) (h _)) (ra.sub (ra.add (h c) (h d)) (h _))

theorem okBounds {R : ℕ → W → Prop} (hr : Bounds R) (he : Bounds E) (m : ℕ) :
    Bounds (fun n => PrefixOK (H := H) m n (R n) (E n)) where
  zero _ := PrefixOK.zero (hr.zero _) (he.zero _)
  mono h hn := liftOK h hn id (fun _ _ => rfl) (fun _ hu => hr.mono hu hn)
    (fun _ hu => he.mono hu hn)
  add h g := PrefixOK.combine h g le_rfl (· + ·) (by intro a b c d;dsimp only;abel)
    (fun _ _ => hr.add) (fun _ _ => he.add)
  sub h g := PrefixOK.combine h g le_rfl (· - ·) (by intro a b c d;dsimp only;abel)
    (fun _ _ => hr.sub) (fun _ _ => he.sub)

end Resolve
end Cyclic.Orders.Coefficients
end
