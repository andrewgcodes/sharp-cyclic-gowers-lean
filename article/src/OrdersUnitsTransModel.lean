import OrdersUnitsTransSlots
import OrdersNetworkQuantRound

/-! The right translation matrix has polynomial cost exactly the
drop in monomial weight. Interleaving therefore defines a proper
filtered group at the output degree D. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Trans
open Nil Nil.Bin Finset
open Nil.Quant (Coeff Whole act)
open Cyclic.Sharp.Balance (Word)
open scoped Classical
set_option autoImplicit false
variable {d : ℕ} (G : Model d) (D : ℕ)

lemma op_axis (i : Fin (dim G)) (s t : ℝ) :
    op G D (axis i s) (axis i t) = axis i (s+t) := by
  have add : axis i (s+t) = axis i s + axis i t := by
    funext j
    by_cases hj : j=i <;> simp [axis,hj]
  apply ext G D
  · rw [base_op,add]
    apply G.ordered
    intro j k hj hk
    have he := (axis_support hj).trans (axis_support hk).symm
    exact le_of_eq (Sum.inl.inj ((order G D).symm.injective he))
  rw [coeff_op,add]
  change _ = coeff G D (axis i s) + coeff G D (axis i t)
  by_cases he : base G D (axis i s) = 0
  · rw [he,Quant.act_zero_base]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  have hi : key G D (.inl j) = i := axis_support hj
  have hc : coeff G D (axis i t) = 0 := by
    funext a
    exact if_neg (fun hb => by cases ((order G D).symm.injective (hb.trans hi.symm)))
  rw [hc,Quant.act_zero]

lemma base_fst : G.WMap (weight G D) (fun x _ => base G D x) := by
  intro i
  simpa only [weight_key,wt,base] using (Word.fst (w:=weight G D) (key G D (.inl i)))
lemma base_snd : G.WMap (weight G D) (fun _ y => base G D y) := by
  intro i
  simpa only [weight_key,wt,base] using (Word.snd (w:=weight G D) (key G D (.inl i)))

lemma substitute {k : ℕ} {f} (hf : Cyclic.Sharp.Balance.Word G.w k f) :
    Cyclic.Sharp.Balance.Word (weight G D) k (fun x _ => f (base G D x) (base G D x)) := by
  induction hf with
  | const q => exact .const q
  | left i _ ih | right i _ ih => exact (base_fst G D i).mul ih
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.mono h

lemma act_word (h : G.step < D) (a : Index G) :
    Cyclic.Sharp.Balance.Word (weight G D) (D - grade G a) (fun x y => act G (base G D x) (coeff G D y) a) := by
  apply Word.sum (F := fun b x y => rho G (base G D x) a b * coeff G D y b)
  intro b _
  by_cases hab : grade G b < grade G a
  · have hr (x) : rho G x a b = 0 := by
      rw [gap G (G.level_one x) a b (by omega),if_neg (ne_of_apply_ne _ hab.ne.symm)]
    simp only [hr,zero_mul]
    exact Word.zero
  have hw := Word.snd (w:=weight G D) (key G D (.inr b))
  rw [weight_key,wt] at hw
  have hb : grade G b ≤ G.step := b.property
  exact ((substitute G D (rho_word G a b)).mul hw).mono (by omega)

lemma op_word (h : G.step < D) (i) : Cyclic.Sharp.Balance.Word (weight G D) (weight G D i)
    (fun x y => op G D x y i) := by
  revert i
  refine keys G D ?_
  rintro (j|a)
  · simp only [weight_key,wt,op,pack_left]
    exact (base_fst G D).prod (base_snd G D) j
  simp only [weight_key,wt,op,pack_right,Pi.add_apply]
  have hw := Word.fst (w:=weight G D) (key G D (.inr a))
  rw [weight_key,wt] at hw
  exact hw.add (act_word G D h a)

variable {G D}

def raw (h : G.step < D) : Raw (dim G) where
  step := D
  w := weight G D
  positive := positive G D h
  degree := degree G D h
  sorted := sorted G D
  mul := op G D
  assoc := op_assoc G D
  axis_add := op_axis G D
  law i := by simpa only [op_zero,zero_op,Pi.zero_apply,add_zero] using (op_word G D h i).mixed
  mul_integral := op_integral G D

abbrev group (h : G.step < D) := (raw h).model

def proj (h : G.step < D) : (group h).Hom G where
  toFun x := base G D ((raw h).encode x)
  mul x y := by rw [Raw.encode_mul];exact base_op G D _ _
  level n x hx i hi :=
    (raw h).encode_level hx (key G D (.inl i)) (by
      change weight G D _ < n
      rw [weight_key]
      exact hi)
  lattice _ hx := base_integral G D ((raw h).encode_integral hx)

def readout (h : G.step < D) (x : Vec (dim G)) :=
  Quant.read G (coeff G D ((raw h).encode x)) 0

lemma readout_form (h : G.step < D) : Form (group h) D (readout h) := by
  let A := Quant.grading (group h)
  have ht := (raw h).encode_deg A (p := id) (Form.variable_at (group h))
  apply A.sum (f := fun i x => coeff G D ((raw h).encode x) i * mon i.val 0)
  intro i _
  have hi := ht (key G D (.inr i))
  change A.deg (weight G D (key G D (.inr i))) _ at hi
  rw [weight_key,wt] at hi
  simpa only [mul_comm (mon i.val 0),id_eq,coeff] using A.scale (mon i.val 0)
    (A.mono (Nat.sub_le D _) hi)

lemma encode_cube {j : ℕ} {h : G.step < D} {w : Vertex j → Vec (dim G)}
    (hw : (group h).Cube w) :
    G.Cube (fun u => base G D ((raw h).encode (w u))) ∧
      ∀ i, BoolPoly (D - grade G i) (fun u => coeff G D ((raw h).encode (w u)) i) := by
  refine ⟨(proj h).cube hw,fun i => ?_⟩
  have hi := (raw h).encode_cube hw (key G D (.inr i))
  change BoolPoly (weight G D (key G D (.inr i))) _ at hi
  rw [weight_key,wt] at hi
  exact hi

#print axioms raw
#print axioms readout_form
#print axioms encode_cube
end Cyclic.Orders.Agreement.Trans
end
