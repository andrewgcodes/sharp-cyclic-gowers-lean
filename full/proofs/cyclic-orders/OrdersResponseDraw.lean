import OrdersResponseSampling
import OrdersLayersExactFourLabels

/-! Restricting independent draws and lifting them back to the
ambient group, without requiring independence after restriction. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
open Counting
variable {H : Type} [Fintype H] [Nonempty H] {k : ℕ}

theorem pr_all {I : Type} [Fintype I] [DecidableEq I] (f : I → H → Prop) :
    pr (fun z : I → H => ∀ i, f i (z i)) = ∏ i, pr (f i) := by
  let J := {z : I → H // ∀ i, f i (z i)}
  let e : J ≃ (∀ i, Subtype (f i)) :=
    ⟨fun z i => ⟨z.val i,z.property i⟩,fun u => ⟨fun i => (u i).val,fun i => (u i).property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Cube.pr_num,← Balls.subsize]
  simp_rw [Cube.pr_num,← Balls.subsize]
  rw [prod_div_distrib]
  apply congrArg₂ (· / ·)
  · unfold size
    rw [Fintype.card_congr e,Fintype.card_pi,Nat.cast_prod]
  · simp [size]

lemma size_draws (H : Type) [Fintype H] (k : ℕ) :
    size (H × (Fin k → H)) = size H ^ (k+1) := by
  rw [size_prod,pow_succ']
  simp [size]

lemma ambient {N : H → Prop} [Nonempty (Subtype N)] (P : H × (Fin k → H) → Prop) :
    pr (fun z : Subtype N × (Fin k → Subtype N) => P (z.1,fun i => z.2 i)) * pr N ^ (k+1)
      ≤ pr P := by
  let e := fun z : Subtype N × (Fin k → Subtype N) => (z.1.val,fun i => (z.2 i).val)
  have h : Function.Injective e := by
    intro u v h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (funext fun i => Subtype.ext (congrFun (congrArg Prod.snd h) i))
  have ht := num_inj (P := fun z => P (e z)) (Q := P) e
    (fun _ h => h) (fun _ _ _ _ he => h he)
  rw [Cube.pr_num,Cube.pr_num,Cube.pr_num,← Balls.subsize N,div_pow,size_draws,
      size_draws,div_mul_div_comm,mul_comm (size (Subtype N)^(k+1)) (size H^(k+1)),
      mul_div_mul_right _ _ (pow_pos (size_pos (Subtype N)) _).ne']
  exact div_le_div_of_nonneg_right ht (pow_nonneg (size_pos _).le _)

end Cyclic.Orders.Joint.Response
end
