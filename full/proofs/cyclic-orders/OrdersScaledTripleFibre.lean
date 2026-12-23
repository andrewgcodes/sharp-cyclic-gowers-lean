import OrdersScaledRawJoin

/-! Keep the two defect tags and the three private
tags together. Nothing here restricts the eventual arbitrary
word used on the reference triple. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Denom.Exact
open Ordered (Idx Row PrefixOK PrefixErr slice)
open NearFour (Vec Formal Lifts)
open NearFour.Metric (Close)
open Walks (Palette)
open Cube (pr pr_mono)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {G Z : Type} [AddCommGroup G] [AddCommGroup Z] [Module ℝ Z]
    {n m p r d k l s b a c j : ℕ}
    {π : Vec r →+ G} {cover : Z →+ G}
    {F : ZMod p → ZMod p → G}
open Drop (Trio)
open NearFour.Exact
variable [Fact (Nat.Prime p)] {E : Table π n m F} {D q L N B : ℕ}
variable {w : Formal (ZMod p)} {R : Charts π cover E j k}

section
def trio (F : ZMod p → ZMod p → G) (t : Trio (ZMod p)) := F t.1 + F t.2.1 + F t.2.2

def label (E : Table π n m F) (t : Trio (ZMod p)) :=
  (E.key t.1 t.2.1,E.key (t.1+t.2.1) t.2.2)

def defs (E : Table π n m F) (t : Trio (ZMod p)) (z : ZMod p) :=
  (E.tag t.1 t.2.1 z,E.tag (t.1+t.2.1) t.2.2 z)

def tag3 (R : Charts π cover E j k) (t : Trio (ZMod p)) (z : ZMod p) :=
  ((R.live t.1).u z,(R.live t.2.1).u z,(R.live t.2.2).u z)

def tag5 (R : Charts π cover E j k) (t : Trio (ZMod p)) (z : ZMod p) :=
  (defs E t z,tag3 R t z)

def readout (R : Charts π cover E j k) (D : ℕ) (x : ZMod p) := (R.live x).raw D

def three (R : Charts π cover E j k) (t : Trio (ZMod p)) :=
  Fin.append (Fin.append (columns R t.1) (columns R t.2.1)) (columns R t.2.2)

lemma untag {t : Trio (ZMod p)} (D : ℕ) (h : w.Valid (tag3 R t)) :
    w.eval (trio (readout R D) t) = D • w.eval (trio F t) := by
  simp only [trio,readout,Formal.eval_add_fun,smul_add]
  rw [Fit.untag _ _ (h.mono (fun _ _ e => congrArg Prod.fst e)),
      Fit.untag _ _ (h.mono (fun _ _ e => congrArg (fun y => y.2.1) e)),
      Fit.untag _ _ (h.mono (fun _ _ e => congrArg (fun y => y.2.2) e))]

#print axioms untag
end

/-! When two triples have both palette indices and
the total in common, the prototype cancels before any
individual multiplier is used. -/
section
def prototype (E : Table π n m F) (t : Trio (ZMod p)) :=
  F (Drop.total t) + E.P (label E t).1 + E.P (label E t).2

lemma trio_error {t : Trio (ZMod p)} (hw : w.length ≤ 2^l) (ht : w.Valid (defs E t)) :
    Close π (2^(l+(m+n+1)+1)) (w.eval (trio F t) - w.eval (prototype E t)) := by
  have h₁ := E.pay t.1 t.2.1 hw (ht.mono (fun _ _ e => congrArg Prod.fst e))
  have h₂ := E.pay (t.1+t.2.1) t.2.2 hw (ht.mono (fun _ _ e => congrArg Prod.snd e))
  rw [pow_succ,mul_two]
  simp only [trio,prototype,Drop.total,label,Formal.eval_add_fun]
  convert h₁.add h₂ using 1
  abel

theorem matched {t t' : Trio (ZMod p)} (ht : Drop.total t = Drop.total t')
    (he : label E t = label E t') (hw : w.length ≤ 2^l) (hd : D ≤ 2^a)
    (hv : w.Valid (tag5 R t)) (hv' : w.Valid (tag5 R t')) :
    Close π (2^(a+(l+(m+n+1)+1+1))) (w.eval (trio (readout R D) t) -
      w.eval (trio (readout R D) t')) := by
  have h₁ := trio_error hw (t:=t) (E:=E) (hv.mono (fun _ _ e => congrArg Prod.fst e))
  have h₂ := trio_error hw (t:=t') (E:=E) (hv'.mono (fun _ _ e => congrArg Prod.fst e))
  have h₃ := Rectify.sub h₁ h₂
  rw [show prototype E t = prototype E t' by unfold prototype;rw [ht,he],
    sub_sub_sub_cancel_right,← mul_two,← pow_succ] at h₃
  rw [untag D (hv.mono (fun _ _ e => congrArg Prod.snd e)),
      untag D (hv'.mono (fun _ _ e => congrArg Prod.snd e)),← smul_sub,pow_add 2 a]
  exact (h₃.nsmul D).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity))

#print axioms matched
end

/-! Cauchy–Davenport gives one short word with any
prescribed horizontal value on a joint fibre of the ten tags.
Only this auxiliary word needs all the tags. -/
section
abbrev Key (n j : ℕ) := (Idx n × Idx n) × Idx j × Idx j × Idx j

def bits (n j : ℕ) := (n+n)+(j+(j+j))

lemma size_key (n j : ℕ) : Fintype.card (Key n j) = 2^(bits n j) := by
  simp only [Key,bits,Fintype.card_prod,Fintype.card_fin,pow_add]

theorem fibre (R : Charts π cover E j k) (t t' : Trio (ZMod p))
    (hp : 2^(bits n j + bits n j + 1) ≤ p) (x : ZMod p) :
    ∃ w : Formal (ZMod p), w.length ≤ 2^(bits n j + bits n j + 1) ∧
      w.eval id = x ∧ w.Valid (tag5 R t) ∧ w.Valid (tag5 R t') := by
  let f (x) : Key n j × Key n j := (tag5 R t x,tag5 R t' x)
  have hf : Fintype.card (Key n j × Key n j) ≤ 2^(bits n j + bits n j) := by
    rw [Fintype.card_prod,size_key,pow_add]
  have h₀ : eps 0 ≤ pr (fun _ : ZMod p => True) := by
    rw [Cube.pr_num,Cube.num_univ,div_self (Counting.size_pos _).ne']
    norm_num [eps]
  obtain ⟨c,hc⟩ := NearFour.PairProof.freeze_finite hf h₀ f
  rw [zero_add] at hc
  obtain ⟨w,hw,he,ht⟩ := NearFour.word_cover _ hc hp x
  have hv : w.Valid f := fun a b hab => (ht a b hab).1.2.trans (ht a b hab).2.2.symm
  exact ⟨w,hw,he,hv.mono fun _ _ h => congrArg Prod.fst h,
    hv.mono fun _ _ h => congrArg Prod.snd h⟩

#print axioms fibre
end

end Cyclic.Orders.Joint.ScaledPair
end
