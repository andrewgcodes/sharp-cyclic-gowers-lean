import OrdersControlReweightDilate

/-! The logarithmic product is a rational polynomial after either
rational change of basis. The degree constraint is imposed separately. -/
noncomputable section
namespace Cyclic.Orders.Nil.Reweight
open Sharp.Balance (Word)
open Sharp.Vertical
set_option autoImplicit false
variable {d e : ℕ}

lemma linear_word (f : VecQ d →ₗ[ℚ] VecQ e) {p : Vec d → Vec d → Vec d}
    (hp : ∀ j, Word 0 0 (fun x y => p x y j)) (i : Fin e) :
    Word (d := d) 0 0 (fun x y => extendQ f (p x y) i) := by
  have h (x : Vec d) : extendQ f x i = ∑ j, x j * (f (Pi.single j 1) i : ℝ) := by
    conv_lhs => rw [← unit_expansion x,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← realQ_unit,extendQ_apply]
    rfl
  simp only [h]
  apply Word.sum (F := fun j x y => p x y j * (f (Pi.single j 1) i : ℝ))
  intro j _
  simpa only [mul_comm ((f (Pi.single j 1) i):ℝ)] using (hp j).scale (f (Pi.single j 1) i)

lemma cross_word {w : Fin d → ℕ} {n : ℕ} {f} (hf : Cross w n f)
    {p q : Vec d → Vec d → Vec d}
    (hp : ∀ j, Word 0 0 (fun x y => p x y j))
    (hq : ∀ j, Word 0 0 (fun x y => q x y j)) :
    Word (d := d) 0 0 (fun x y => f (p x y) (q x y)) := by
  induction hf with
  | zero => exact Word.zero
  | pair i j => exact (hp i).mul (hq j)
  | left i _ ih => exact (hp i).mul ih
  | right i _ ih => exact (hq i).mul ih
  | scale r _ ih => exact ih.scale r
  | add _ _ ih ig => exact ih.add ig
  | mono _ _ ih => exact ih

namespace Chart
variable {s : ℕ} {P : ℕ → Submodule ℚ (VecQ d)} (B : Chart P s) (G : Model d)

theorem polynomial (i : Fin d) : Word (d := d) 0 0 (fun x y => B.op G x y i) := by
  have hx : ∀ i, Word (d := d) 0 0 (fun x _ => B.fromBasis x i) :=
    linear_word _ (p := fun x _ => x) Word.fst
  have hy : ∀ i, Word (d := d) 0 0 (fun _ y => B.fromBasis y i) :=
    linear_word _ (p := fun _ y => y) Word.snd
  apply linear_word B.f.toLinearMap
    (p := fun x y => G.logMul (B.fromBasis x) (B.fromBasis y)) _ i
  intro j
  have h := cross_word (G.logMul_law j)
    (p := fun x _ => B.fromBasis x) (q := fun _ y => B.fromBasis y) hx hy
  simpa only [sub_add_cancel] using h.add ((hx j).add (hy j))

#print axioms polynomial
end Chart
end Cyclic.Orders.Nil.Reweight
