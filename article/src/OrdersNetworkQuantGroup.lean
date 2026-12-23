import OrdersNetworkQuantAction
import OrdersShortQuantWord
import OrdersCoordLogWord

noncomputable section
namespace Cyclic.Orders.Nil.Quant
open Finset Bin
open scoped Classical BigOperators Matrix
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

open Cyclic.Sharp.Balance (Word)

lemma op_axis (i : Fin (dim G)) (s t : ℝ) :
    op G (axis i s) (axis i t) = axis i (s+t) := by
  have add : axis i (s+t) = axis i s + axis i t := by
    funext j
    by_cases hj : j = i <;> simp [axis,hj]
  have addc : coeff G (axis i (s+t)) = coeff G (axis i s) + coeff G (axis i t) := by
    rw [add]
    funext a
    simp only [Pi.add_apply,coeff]
    split <;> simp
  apply ext
  · rw [base_op,add]
    apply G.ordered
    intro j k hj hk
    have he := (axis_support hj).trans (axis_support hk).symm
    exact le_of_eq (Sum.inl.inj ((order G).symm.injective he))
  rw [coeff_op,addc]
  by_cases he : base G (axis i s) = 0
  · rw [he,act_zero_base]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  have hi : key G (.inl j) = i := axis_support hj
  have hc : coeff G (axis i t) = 0 := by
    funext a
    unfold coeff
    split
    next h =>
      exact if_neg (fun hb => by cases ((order G).symm.injective (hb.trans hi.symm)))
    rfl
  rw [hc,act_zero]

lemma base_fst : G.WMap (weight G) (fun x _ => base G x) := by
  intro i
  simpa only [weight_key,wt,base] using (Word.fst (w:=weight G) (key G (.inl i)))
lemma base_snd : G.WMap (weight G) (fun _ y => base G y) := by
  intro i
  simpa only [weight_key,wt,base] using (Word.snd (w:=weight G) (key G (.inl i)))

lemma substitute {k : ℕ} {f} (hf : Word G.w k f) :
    Word (weight G) k (fun x _ => f (base G x) (base G x)) := by
  induction hf with
  | const q => exact .const q
  | left i _ ih | right i _ ih => exact (base_fst G i).mul ih
  | add _ _ ih ig => exact ih.add ig
  | mono e _ ih => exact ih.mono e

lemma act_word (a : Index G) :
    Word (weight G) (G.step - grade G a) (fun x y => act G (base G x) (coeff G y) a) := by
  apply Word.sum (F := fun b x y => rho G (base G x) a b * coeff G y b)
  intro b _
  by_cases hb : grade G b < G.step
  · by_cases hab : grade G b < grade G a
    · have hr (x) : rho G x a b = 0 := by
        rw [gap G (G.level_one x) a b (by omega),if_neg (ne_of_apply_ne _ hab.ne.symm)]
      simp only [hr,zero_mul]
      exact Word.zero
    simp only [coeff,dif_pos hb]
    have hw := Word.snd (w:=weight G) (key G (.inr ⟨b,hb⟩))
    rw [weight_key,wt] at hw
    exact ((substitute G (rho_word G a b)).mul hw).mono (by dsimp; omega)
  simp only [coeff,dif_neg hb,mul_zero]
  exact Word.zero

lemma op_word (i) : Word (weight G) (weight G i) (fun x y => op G x y i) := by
  revert i
  apply keys
  rintro (j|a)
  · simp only [weight_key,wt,op,pack_left]
    exact (base_fst G).prod (base_snd G) j
  simp only [weight_key,wt,op,pack_right,Pi.add_apply,coeff_low]
  have h := Word.fst (w:=weight G) (key G (.inr a))
  rw [weight_key,wt] at h
  exact h.add (act_word G a.val)

def raw : Raw (dim G) where
  step := G.step
  w := weight G
  positive := positive G
  degree := degree G
  sorted := sorted G
  mul := op G
  assoc := op_assoc G
  axis_add := op_axis G
  law i := by
    simpa only [op_zero,zero_op,Pi.zero_apply,add_zero] using (op_word G i).mixed
  mul_integral := op_integral G

abbrev group := (raw G).model

def graph (J : Coeff G) (x : Vec d) : Vec (dim G) := pack G x (J - act G x J)
lemma coeff_graph (J x) : coeff G (graph G J x) = J - act G x J := by
  apply coeff_pack
  intro a h
  rw [Pi.sub_apply,act_top G _ _ _ h,sub_self]

def lift (J : Coeff G) (hJ : Whole G J) : G.Hom (group G) where
  toFun x := (raw G).decode (graph G J x)
  mul x y := by
    rw [← Raw.decode_mul]
    congr 1
    change graph G J _ = op G _ _
    simp only [op,graph,base_pack]
    rw [show coeff G (pack G x (J - act G x J)) = _ from coeff_graph G J x,
      show coeff G (pack G y (J - act G y J)) = _ from coeff_graph G J y,
      act_mul,act_sub,sub_add_sub_cancel]
  level n x hx := by
    apply (raw G).decode_level
    change ∀ i, weight G i < n → graph G J x i = 0
    apply keys
    rintro (j|a) <;> rw [weight_key,wt] <;> intro h
    · rw [graph,pack_left,hx j h]
    rw [graph,pack_right,Pi.sub_apply,act_level G hx _ _ (by omega),sub_self]
  lattice x hx := by
    apply (raw G).decode_integral
    apply pack_integral G hx
    intro a
    obtain ⟨m,hm⟩ := hJ a
    obtain ⟨n,hn⟩ := act_whole G hx hJ a
    exact ⟨m-n,by rw [Int.cast_sub,Pi.sub_apply,hm,hn]⟩

#print axioms raw
#print axioms lift

end Cyclic.Orders.Nil.Quant
end
