import OrdersNoiseSumFibre

/-! Independent digits give the uniform measure on the
entire coefficient box, even when distinct words evaluate to
the same element of the group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}
variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}
variable {α β ω : Type} [Fintype α] [Fintype β] [Fintype ω]


variable {k M : ℕ} [NeZero M]

def digits (a : Fin k → Fin M) : Fin k → ℤ := fun i => (a i).val

def segment (M : ℕ) [NeZero M] (x : G) : Law G :=
  (Law.unif (Fin M)).map fun a => a.val • x

lemma segment_price {A : ℕ → G → Prop} (hA : Mask.Additive A) {x : G}
    (hx : A n x) (hc : cap Z (A (M*n)) ≤ ε) : Z.cost (segment M x) ≤ ε := by
  refine (le_cap Z ?_).trans hc
  intro y hy
  obtain ⟨a,_,rfl⟩ := (Law.map_support _ _ _).mp hy
  exact hA.2.1 (Nat.mul_le_mul_right n a.isLt.le) _ (hA.mult hx a.val)

private lemma uniform [Nonempty α] (f : α → ℝ) :
    (Law.unif α).avg f = 𝔼 i, f i := by
  rw [Fintype.expect_eq_sum_div_card,Law.avg]
  simp only [Law.unif,← mul_sum,div_eq_inv_mul]

theorem box_product (M : ℕ) [NeZero M] (v : Fin k → G) :
    (Law.unif (Fin k → Fin M)).map (fun a => ev v (digits a)) =
      product k (fun i => segment M (v i)) := by
  induction k with
  | zero =>
    apply Law.avg_ext
    intro w
    simp [product,ev]
  | succ k ih =>
    rw [product,← ih (fun i => v i.succ)]
    apply Law.avg_ext
    intro w
    rw [Law.avg_map,Law.avg_conv,Law.avg_map,uniform,uniform,average_cons]
    apply expect_congr rfl
    intro r _
    rw [segment,Law.avg_map,uniform]
    apply expect_congr rfl
    intro a _
    simp only [ev,digits,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,natCast_zsmul]
    rw [add_comm]

#print axioms segment_price
#print axioms box_product

end Cyclic.Orders.Joint.Smoothed
end
