import OrdersStarOutput

/-! A corrected response has exactly the designated replica
coordinates. The argument uses the true incidence identity only
on the historical stars. -/
noncomputable section
namespace Cyclic.Orders.Joint.Menu
open Finset
open Cube (pr)
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false


namespace Correction
variable {J V L : Type} [AddCommGroup V] [Fintype J] {p k D : ℕ}
  [Fact (Nat.Prime p)] {S : J → ZMod p → Prop} {w : J → ℤ} {a a₀ : ZMod p}
  {T : ZMod p → Prop} (C : Correction S w a a₀ k T D)

theorem sum_identity (f : J → ZMod p → V) (g : L → J → ZMod p → V)
    (Q : J → ZMod p → L → V)
    (ha : ∀ j, w j ≠ 0 → S j a ∧ S j a₀)
    (he : ∀ j b, S j b → ∀ i, f j b - g i j b = Q j b i)
    (i : L) :
    C.result f - C.result (g i) = C.result Q i := by
  have h (u : J × ZMod p → ℤ) (hu : Supported (Function.uncurry S) u) :
      eval (Function.uncurry f) u - eval (Function.uncurry (g i)) u =
        eval (Function.uncurry Q) u i := by
    rw [← eval_sub]
    have h' := eval_eq (f:=fun y => Function.uncurry f y - Function.uncurry (g i) y)
      (g:=fun y => Function.uncurry Q y i) u (fun y hy => he _ _ (hu y hy) i)
    rw [h']
    simp only [eval,Finset.sum_apply,Pi.smul_apply]
  obtain ⟨hu,hv⟩ := C.support ha
  unfold result
  rw [add_sub_add_comm,h _ hu,← smul_sub,h _ hv,Pi.add_apply,Pi.smul_apply]

theorem purity (f : J → ZMod p → V) (g : L → J → ZMod p → V)
    (q : J → ZMod p → L → V) (r : ZMod p → L → V) (s : J → L → V)
    (ha : ∀ j, w j ≠ 0 → S j a ∧ S j a₀)
    (he : ∀ j b, S j b → ∀ i, f j b - g i j b = q j b i + r b i + s j i)
    (hw : ∑ j, w j = 0)
    (hq : ∀ t v, T t → T v → Matches C.u w q t v)
    (hr : ∀ t v, T t → T v → Matches C.u w (fun _ => r) t v)
    (hs : ∀ t v, T t → T v → Matches C.u w (fun j _ => s j) t v)
    (i : L) :
    C.result f - C.result (g i) = eval (fun j => q j a - q j a₀) w i := by
  let Q := fun j b => q j b + r b + s j
  rw [C.sum_identity f g Q ha he]
  have H : ∀ t v, T t → T v → Matches C.u w Q t v := by
    intro t v ht hv
    have h (z) : eval (Function.uncurry Q) z = eval (Function.uncurry q) z +
        eval (Function.uncurry (fun _ : J => r)) z +
        eval (Function.uncurry (fun j (_ : ZMod p) => s j)) z := by
      simp only [Q,eval,Function.uncurry,smul_add,sum_add_distrib]
    rw [Matches,h,h,hq _ _ ht hv,hr _ _ ht hv,hs _ _ ht hv]
  have hQ : (fun j => Q j a - Q j a₀) = fun j => (q j a - q j a₀) + (r a - r a₀) := by
    funext j
    unfold Q
    abel
  rw [C.preserves Q H,hQ]
  have hconst : eval (fun _ : J => r a - r a₀) w = 0 := by rw [eval_constant,hw,zero_smul]
  rw [show eval (fun j => q j a - q j a₀ + (r a - r a₀)) w =
      eval (fun j => q j a - q j a₀) w + eval (fun _ => r a - r a₀) w by
    simp only [eval,smul_add,sum_add_distrib],hconst,add_zero]

#print axioms purity
end Correction
end Cyclic.Orders.Joint.Menu
end
