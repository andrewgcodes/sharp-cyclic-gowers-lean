import OrdersGowersRegularDefs
import GowersCS

/-! Expand only the base factor of the uniformity average. All other
vertices still use the original unit-bounded function. This charges
one error in mean absolute value and the other in uniformity. -/
noncomputable section
namespace Cyclic.Orders.Nil.Regular
open Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s p d D n : ℕ} {δ η ε : ℝ}

open Gowers
variable {H : Type} [AddCommGroup H] [Fintype H]

def opened (s : ℕ) (f g : H → ℂ) :=
  mixed (fun w : Vertex s => if w = ∅ then g else f)

lemma opened_formula (s : ℕ) (f g : H → ℂ) :
    opened s f g = 𝔼 h : Fin s → H, 𝔼 x, g x *
      ∏ w ∈ (univ.erase (∅ : Vertex s)), twist w.card (f (vertex h x w)) := by
  unfold opened mixed
  refine expect_congr rfl fun h _ => expect_congr rfl fun x _ => ?_
  rw [cube,← mul_prod_erase _ _ (mem_univ (∅ : Vertex s)),if_pos rfl,vertex_empty]
  apply congrArg (g x * ·)
  exact prod_congr rfl fun _ hw => by rw [if_neg (mem_erase.mp hw).1]

lemma opened_add (s : ℕ) (f g h : H → ℂ) :
    opened s f (fun x => g x + h x) = opened s f g + opened s f h := by
  simp only [opened_formula,add_mul,expect_add_distrib]

lemma opened_mean (s : ℕ) {f : H → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (e : H → ℂ) :
    ‖opened s f e‖ ≤ 𝔼 x, ‖e x‖ := by
  rw [opened_formula]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  refine expect_le univ_nonempty fun h _ => ?_
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  refine expect_le_expect fun x _ => ?_
  rw [norm_mul,norm_prod]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact prod_le_one (fun _ _ => norm_nonneg _) fun w _ => by rw [norm_twist]; exact hf _

lemma opened_uniform (s : ℕ) (f g : H → ℂ) :
    ‖opened s f g‖ ≤ U s g * U s f ^ (2^s-1) := by
  unfold opened
  apply (gowers_CS _).trans_eq
  rw [← mul_prod_erase _ _ (mem_univ (∅ : Vertex s)),if_pos rfl]
  apply congrArg (U s g * ·)
  have he : (univ.erase (∅ : Vertex s)).card = 2^s-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_finset,Fintype.card_fin]
  rw [← he,← prod_const]
  exact prod_congr rfl fun _ hw => by rw [if_neg (mem_erase.mp hw).1]

theorem base_inequality (s : ℕ) {f g e r : H → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hd : ∀ x, f x = g x + e x + r x) :
    U s f ^ (2^s) ≤ (U s g + U s r) * U s f ^ (2^s-1) + (𝔼 x, ‖e x‖) := by
  have he : U s f ^ (2^s) = ‖opened s f f‖ := by
    simp only [opened,ite_self,U_pow_norm]
  have hsplit : opened s f f = opened s f g + opened s f r + opened s f e := by
    calc
      _ = opened s f (fun x => g x + r x + e x) := by
        apply congrArg (opened s f)
        funext x; rw [hd]; ring
      _ = _ := by rw [opened_add,opened_add]
  rw [he,hsplit,add_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans
    (add_le_add (opened_uniform _ _ _) (opened_uniform _ _ _))) (opened_mean _ hf _)

theorem structured_large (s : ℕ) {f g e r : H → ℂ} (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hd : ∀ x, f x = g x + e x + r x) (hu : δ ≤ U s f)
    (he : (𝔼 x, ‖e x‖) ≤ δ^(2^s)/4) (hr : U s r ≤ δ/4) :
    δ/2 ≤ U s g := by
  let q := (2:ℕ)^s
  have hq : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
  have hpos : 0 < U s f := hδ.trans_le hu
  have ht : 0 < U s f ^ (q-1) := pow_pos hpos _
  have hl : (𝔼 x, ‖e x‖) ≤ δ/4 * U s f ^ (q-1) := by
    apply he.trans
    change δ^q / 4 ≤ _
    calc
      _ = δ/4 * δ ^ (q-1) := by rw [div_mul_eq_mul_div,← pow_succ',Nat.sub_add_cancel hq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hu _) (by positivity)
  have hs := base_inequality s hf hd
  change U s f ^ q ≤ (U s g + U s r) * U s f ^ (q-1) + (𝔼 x, ‖e x‖) at hs
  have hh : U s f ^ q = U s f * U s f ^ (q-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hq]
  rw [hh] at hs
  have hb : U s f ≤ U s g + U s r + δ/4 := by
    apply le_of_mul_le_mul_right _ ht
    rw [add_mul]
    exact hs.trans (add_le_add le_rfl hl)
  linarith

#print axioms base_inequality
#print axioms structured_large

end Cyclic.Orders.Nil.Regular
end
