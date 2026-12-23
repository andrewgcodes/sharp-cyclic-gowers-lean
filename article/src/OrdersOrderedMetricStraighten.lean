import OrdersOrderedMetricRelation
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

namespace Resolve
variable [AddCommGroup H] [AddCommGroup V] [AddCommGroup U] [AddCommGroup W]

/-- Pass all the ordered relations to the projected model. Each defect
class uses its own actual representative, so an uncontrolled prototype
does not need to have a short coordinate lift. -/
theorem straighten {b : ℕ} {P : V → Prop} {Z : ℕ → V → Prop}
    {R E : ℕ → W → Prop} {A : ℕ → V → U → Prop}
    (hb : 1 ≤ b) (hz : Bounds Z) (hr : Bounds R) (he : Bounds E)
    (ra : Relation A) (π : U →+ W) {F : Row m H V} {T : Row m H U}
    (hf : PrefixOK m n P (Z n) F) (ht : ∀ p, A n (F p) (T p))
    (hR : ∀ p, R (b*n) (π (T p)))
    (hE : ∀ j, j ≤ 2^m*(6*n) → ∀ v u, A j v u → Z j v → E (b*j) (π u)) :
    PrefixOK m (8^m*(b*n)) (R (8^m*(b*n))) (E (8^m*(b*n))) (fun p => π (T p)) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact hR _
  | succ m ih =>
    let j := 8^m*(b*n)
    let l := b*(2^m*(6*n))
    let K := 8^(m+1)*(b*n)
    have hK : K = 8*j := by unfold K j; ring
    have hj : n ≤ j := (Nat.le_mul_of_pos_left _ hb).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
    have hl : l ≤ K := by
      have hle := Nat.mul_le_mul_right (b*n) (Nat.pow_le_pow_left (by decide : 2 ≤ 8) m)
      rw [hK,show l = 6*(2^m*(b*n)) by unfold l;ring]
      unfold j
      omega
    obtain ⟨hs,D,_,hd⟩ := hf
    choose k hk using hd
    let X := slice F
    let Y := slice T
    let Y' := fun t p => π (Y t p)
    let reg := okBounds (H := H) hr he m
    let err := Cut.errors (H := H) he m
    have hy (t) : PrefixOK m j (R j) (E j) (Y' t) := by
      refine ih (F := X t) (T := Y t) (hs t) (fun _ => ht _) (fun _ => hR _) ?_
      intro i hi
      exact hE i (hi.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ m))))
    have hw (t u v w : H) (h : k t u = k v w) :
        PrefixErr m l (E l) (Cube.defect Y' t u - Cube.defect Y' v w) := by
      have h₁ := (Cut.errors hz m).sub (hk t u) (hk v w)
      rw [h,sub_sub_sub_cancel_right] at h₁
      have h₂ : PrefixErr m (6*n) (Z (6*n)) (Cube.defect X t u - Cube.defect X v w) :=
        (Cut.errors hz m).mono h₁ (by omega)
      have hh := narrow hb hz ra π (T := Cube.defect Y t u - Cube.defect Y v w)
        h₂ (matched (ra.pi (Fin m → H)) (X := X) (Y := Y) (fun _ _ => ht _) t u v w)
        (hE _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))))
      simp only [Cube.defect,Pi.sub_apply,Pi.add_apply,map_sub,map_add] at hh
      exact hh
    refine ⟨fun t => reg.mono (hy t) (show j ≤ K by omega),?_⟩
    exact centered reg err k Y' hy hw (by omega : n ≤ K) (by omega) hl

end Resolve
end Cyclic.Orders.Coefficients
end
