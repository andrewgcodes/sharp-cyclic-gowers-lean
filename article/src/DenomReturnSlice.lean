import DenomReturnDefs

/-! Average over kernel sections without loss of relative density. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}

variable [NeZero p]

theorem ρ_rep (x : H p j) : ρ p j (rep x) = x := by
  funext i
  change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (↑(x i).val) = x i
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem ρ_slice (w x : H p j) : ρ p j (slice w x) = x := by
  rw [slice,map_add,map_nsmul,ρ_rep,ρ_rep]
  funext i
  simp [nsmul_eq_mul]

theorem slice_surjective (p j : ℕ) [NeZero p] :
    Function.Surjective (fun z : H p j × H p j => slice z.1 z.2) := by
  intro z
  let x : H p j := fun i => (z i).val
  let w : H p j := fun i => (↑((z i).val / p) : ZMod p)
  refine ⟨(w,x),?_⟩
  funext i
  have hp : 0 < p := NeZero.pos p
  have hh : (z i).val / p < p := (Nat.div_lt_iff_lt_mul hp).mpr
    (by simpa only [sq] using (z i).val_lt)
  change (↑(x i).val : ZMod (p^2)) + p • (↑(w i).val : ZMod (p^2)) = z i
  simp only [x,w,ZMod.val_natCast_of_lt hh,ZMod.val_natCast,
    nsmul_eq_mul,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

def sliceEquiv (p j : ℕ) [NeZero p] : H p j × H p j ≃ J p j :=
  Equiv.ofBijective (fun z => slice z.1 z.2)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨slice_surjective p j,by
      simp [H,J,Fintype.card_prod,ZMod.card,sq,mul_pow]⟩)

theorem slice_pr (P : J p j → Prop) :
    pr (fun z : H p j × H p j => P (slice z.1 z.2)) = pr P := by
  rw [pr_num,pr_num,num_sum,num_sum]
  apply congrArg₂ (· / ·)
  · exact Equiv.sum_comp (sliceEquiv p j) (fun x => if P x then (1:ℝ) else 0)
  · rw [size,size,Fintype.card_congr (sliceEquiv p j)]

theorem pr_ρ (A : H p j → Prop) : pr (fun z => A (ρ p j z)) = pr A := by
  rw [← slice_pr,pr_pair (fun w x => A (ρ p j (slice w x)))]
  simp only [ρ_slice,Law.avg_const]

theorem good_avg {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    ∃ x, (Law.unif X).avg f ≤ f x := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x,Law.avg_of_le _ (fun y _ => hx y (mem_univ y))⟩

theorem fix_slice (P : J p j → Prop) :
    ∃ w : H p j, pr P ≤ pr (fun x => P (slice w x)) := by
  rw [← slice_pr,pr_pair (fun w x => P (slice w x))]
  exact good_avg _

theorem Output.fixed {A : H p j → Prop} {f : H p j → ℝ} (h : Output l m A f) :
    Fixed l m A f := by
  obtain ⟨g,hg,he⟩ := h
  let P := fun z => A (ρ p j z) ∧ f (ρ p j z) = g z
  have hp : 1/2^l ≤ pr P := by rw [le_pr,div_mul_eq_mul_div,one_mul]; exact he
  obtain ⟨w,hw⟩ := fix_slice P
  have hh := hp.trans hw
  simp only [P,ρ_slice,le_pr,div_mul_eq_mul_div,one_mul] at hh
  exact ⟨w,g,hg,hh⟩

theorem fixed_of_statement (h : Statement) : FixedStatement := by
  obtain ⟨C,T,h⟩ := h
  refine ⟨C,T,?_⟩
  intro n p j _ hn hp ht A f he
  exact (h hn hp ht A f he).fixed

#print axioms sliceEquiv
#print axioms fixed_of_statement
end Cyclic.Denom.Return
end
