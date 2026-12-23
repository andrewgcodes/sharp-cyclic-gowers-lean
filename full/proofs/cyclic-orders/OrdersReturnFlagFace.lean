import OrdersReturnFlagDirections
import OrdersFlagDefs

/-! Group every nonterminal vertex according to one coordinate it
misses. Each group is a bounded multiplier invariant in that direction. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
namespace Removal
variable {p r m : ℕ}

abbrev Space (p r : ℕ) := X p r × ZMod p

def axis (i : Fin r) : ZMod p →+ Space p r :=
  AddMonoidHom.mk' (fun x => (Pi.single i x,0)) fun x y => by
    simp only [Pi.single_add,Prod.mk_add_mk,add_zero]

def upper (z : Space p r) := vertex z.1 z.2 univ

def choice (hr : 1 ≤ r) (w : Word r) : Fin r :=
  if h : ∃ i, i ∉ w then Classical.choose h else ⟨0,hr⟩

lemma misses (hr : 1 ≤ r) {w : Word r} (hw : w ≠ univ) : choice hr w ∉ w := by
  have h : ∃ i, i ∉ w := by by_contra! h; exact hw (eq_univ_of_forall h)
  rw [choice,dif_pos h]
  exact Classical.choose_spec h

def entry (F : Word r → ZMod p → ℂ) (z : Space p r) (w : Word r) :=
  twist (r-w.card) (F w (vertex z.1 z.2 w))

def block (hr : 1 ≤ r) (F : Word r → ZMod p → ℂ) (u : Fin r → X p r → ℂ)
    (i : Fin r) (z : Space p r) :=
  u i z.1 * ∏ w ∈ (univ.erase (univ : Word r)) with choice hr w = i, entry F z w

lemma block_bound (hr : 1 ≤ r) (F : Word r → ZMod p → ℂ) (hF : ∀ w, Bdd (F w))
    (u : Fin r → X p r → ℂ) (hu : ∀ i, Bdd (u i)) (i : Fin r) (z : Space p r) :
    ‖block hr F u i z‖ ≤ 1 := by
  rw [block,norm_mul,norm_prod]
  refine mul_le_one₀ (hu i _) (prod_nonneg fun _ _ => norm_nonneg _) ?_
  exact prod_le_one (fun _ _ => norm_nonneg _) fun w _ =>
    (norm_twist _ _).le.trans (hF w _)

lemma block_invariant (hr : 1 ≤ r) (F : Word r → ZMod p → ℂ) (u : Fin r → X p r → ℂ)
    (hu : ∀ i h a, u i (Function.update h i a) = u i h)
    (i : Fin r) (z : Space p r) (a : ZMod p) :
    block hr F u i (z + axis i a) = block hr F u i z := by
  have he : (z+axis i a).1 = Function.update z.1 i (z.1 i+a) := by
    funext j
    by_cases h : j = i <;> simp [axis,h]
  rw [block,block,he,hu]
  congr 1
  refine prod_congr rfl fun w hw => ?_
  obtain ⟨hw,hi⟩ := mem_filter.mp hw
  have hn : i ∉ w := hi ▸ misses hr (mem_erase.mp hw).1
  have hv : vertex (z + axis i a).1 (z + axis i a).2 w = vertex z.1 z.2 w := by
    rw [vertex,vertex,he,show (z + axis i a).2 = z.2 by simp [axis]]
    exact congrArg (z.2 + ·) (sum_congr rfl fun j hj =>
      Function.update_of_ne (fun (hji : j = i) => hn (hji ▸ hj)) _ _)
  rw [entry,entry,hv]

lemma factorize (hr : 1 ≤ r) (F : Word r → ZMod p → ℂ) (u : Fin r → X p r → ℂ)
    (P : X p r → ℂ) (z : Space p r) :
    corner F z.1 z.2 * (P z.1 * ∏ i, u i z.1) =
      F univ (upper z) * P z.1 * ∏ i, block hr F u i z := by
  have h : entry F z univ = F univ (upper z) := by
    simp [entry,upper,twist]
  unfold block
  rw [prod_mul_distrib,prod_fiberwise,← h]
  change (∏ w, entry F z w) * _ = _
  rw [← mul_prod_erase univ (entry F z) (mem_univ univ)]
  ring

def masked (s h : X p r) (w : Word r) : X p r := s + w.piecewise h 0

lemma shifted (s h : X p r) (x : ZMod p) (w : Word r) :
    ((s,x) + ∑ i ∈ w, axis i (h i)) = (masked s h w,x) := by
  apply Prod.ext
  · funext j
    simp only [axis,AddMonoidHom.mk'_apply,Prod.fst_add,Prod.fst_sum,Pi.add_apply,
      Finset.sum_apply,Finset.sum_pi_single,masked]
    by_cases hj : j ∈ w <;> simp [hj]
  · simp [axis,Prod.snd_sum]

lemma upper_shift (s h : X p r) (x : ZMod p) (w : Word r) :
    upper (masked s h w,x) = vertex h (x + ∑ i, s i) w := by
  rw [upper,vertex,vertex]
  simp only [masked,Pi.add_apply,sum_add_distrib]
  rw [← add_assoc]
  have he : ∑ i, w.piecewise h (0 : X p r) i = ∑ i ∈ w, h i := by
    simp only [Finset.piecewise, Pi.zero_apply,← sum_filter]
    rw [filter_mem_eq_inter,univ_inter]
  rw [he]

#print axioms factorize
#print axioms upper_shift
end Removal
end Cyclic.Orders.Flag
end
