import OrdersNetworkLiftBinary

/-! A horizontal relation with bounded integer weights gives a short
rational combination of actual defect labels, up to controlled cost. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Cube Short Short.Lift
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {n j a b m d Q p e t : ℕ}
namespace LinearLift
variable {B : Balls V} {D : Finset V} {x y : V} {f : H → V}

lemma Near.zsmul (h : Near B D m x) (hs : Stable B) {z : ℤ} (hz : z.natAbs ≤ 2^j) :
    Near B D (m+j) (z • x) := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨_,hv.zsmul hz,by rw [← smul_sub,← Int.cast_smul_eq_zsmul ℚ];exact B.mono (Nat.le_add_right _ _) (hs _ he)⟩

lemma Defects.signed (h : Defects B D f) (hs : Stable B)
    {z : ℤ} (hz : z.natAbs < 2^j) (x : H) :
    Near B D (5*j+5) (z • f x - f (z • x)) := by
  obtain ⟨a,rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simp only [Int.natAbs_natCast] at hz
    rw [natCast_zsmul,natCast_zsmul]
    exact (h.binary hs hz x).mono (by omega)
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at hz
  simp only [neg_smul,natCast_zsmul]
  have he := ((h.binary hs hz x).neg.sub (h.one (a • x) (-(a • x)))).sub h.zero
  simp only [defect,add_neg_cancel] at he
  convert he using 1
  abel

lemma Defects.letter (h : Defects B D f) (hs : Stable B)
    {z : ℤ} (hz : z.natAbs < 2^j) (x y : H) :
    Near B D (6*j+7) (z • (f x - f y) - f (z • (x-y))) := by
  have ha := ((h.one (x-y) y).neg.zsmul hs hz.le).add (h.signed hs hz (x-y))
  simp only [defect,sub_add_cancel] at ha
  convert ha using 1
  · omega
  · simp only [smul_sub,smul_add,smul_neg]; abel

omit [Module ℚ V] in
lemma Defects.fold (h : Defects B D f) {ι : Type} (s : Finset ι) (X : ι → H) (Y : ι → V)
    (hy : ∀ i, Near B D n (Y i - f (X i))) :
    Near B D (s.card*(n+3)+1) ((∑ i ∈ s, Y i) - f (∑ i ∈ s, X i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.zero.neg
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,card_insert_of_notMem hi]
    convert ((hy i).add ih).add (h.one (X i) (∑ j ∈ s, X j)) using 1
    · rw [add_mul,one_mul];omega
    · rw [defect]; abel

lemma Defects.word (h : Defects B D f) (hs : Stable B) {S : H → Prop}
    {u : H} {v : V} (hw : Weighted f S j m u v) :
    Near B D (m*(6*j+10)+1) (v - f u) := by
  obtain ⟨a,b,c,hc,rfl,rfl⟩ := hw
  simpa only [card_univ,Fintype.card_fin] using h.fold univ
    (fun i => c i • (a i-b i)) (fun i => c i • (f (a i)-f (b i)))
    (fun i => h.letter hs (hc i).2.2 _ _)

lemma Defects.relation (h : Defects B D f) (hs : Stable B) {S : H → Prop}
    (hw : Balls.relation (fun a => a) f S 9 j x) : Near B D (100*(j+1)) x := by
  obtain ⟨a,b,c,hc,he,hv⟩ := hw
  have hw' : Weighted f S j 9 0 x := ⟨a,b,c,hc,he.symm,hv⟩
  have ht := (h.word hs hw').add h.zero
  rw [sub_add_cancel] at ht
  exact ht.mono (by omega)

#print axioms Defects.word
#print axioms Defects.relation
end LinearLift
end Cyclic.Orders.Agreement
end
