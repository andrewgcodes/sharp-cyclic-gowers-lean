import OrdersMixedReturnFinal

/-! A scalar chain of length two is a joint chain
with one output coordinate. Its new rank is quadratic in the
scale, above the charge for the initial list. -/
noncomputable section
namespace Cyclic.Orders.Joint.Triplet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx Row slice D)
open Coefficients (chain tag)
open NearFour (Vec Formal)
open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (IBox)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n e d r j b l k s m : ℕ} [NeZero p] {W : Vec d} {U : Vec r}

section
variable {H : Type} [AddCommGroup H]

def vector (f : Row k H ℝ) : Row k H (Vec 1) := fun x _ => f x

lemma as_vector {f : Row k H ℝ} (h : chain (boxBalls e W) k n f) :
    chain (boxes 1 e W) k n (vector f) := by
  refine Ordered.PrefixOK.combine h
    (Ordered.PrefixOK.zero (l:=0) (R:=fun _ : ℝ => True) (E:=(boxBalls e W).near 0)
      trivial ((boxBalls e W).zero 0)) le_rfl (fun a _ _ => a) ?_ ?_ ?_
  · intro a b c d
    rfl
  · exact fun _ _ _ _ => trivial
  · exact fun _ _ ha _ _ => ha

omit [AddCommGroup H] in
lemma first_tag {g : Row k H (Vec 1)} (h : D k n g) :
    D k n (fun x => g x 0) := by
  exact h.combine (D.zero (V:=Vec 1) (l:=0)) le_rfl (fun a _ => a 0) (fun _ _ _ _ => rfl)

theorem scalar (A : ℕ) (ha : 1 ≤ A) :
    ∃ L C N : ℕ, 1 ≤ L ∧ 1 ≤ C ∧ ∀ {p n d e : ℕ} [NeZero p],
      N ≤ n → 2 ≤ n → d ≤ A*n^3 → e ≤ n → p ≤ 2^(n^2+1) →
      ∀ {W : Vec d} {f : Row 2 (ZMod p) ℝ}, chain (boxBalls e W) 2 n f →
        ∃ (g : Row 2 (ZMod p) ℝ) (U : Vec (C*(1+d+n^2))),
          D 2 (L*n) g ∧ ∀ x, IBox (L*n) U (f x - g x) := by
  obtain ⟨L,C,N,hL,hC,h⟩ := PairVector.box A ha
  refine ⟨L,C,N,hL,hC,?_⟩
  intro p n d e _ hN hn hd he hp W f hf
  obtain ⟨g,r,Y,hg,hr,hY⟩ := h hN hn le_rfl (Nat.mul_pos ha (by omega)) hd he hp (as_vector hf)
  rw [one_mul] at hr
  obtain ⟨U,hU⟩ := NearFour.Three.box_pad hr Y
  exact ⟨_,U,first_tag hg,fun x => hU _ _ (hY x 0)⟩

#print axioms as_vector
#print axioms first_tag
#print axioms scalar
end

/-! Expose both ordered labels of a two-variable
error. After a collision of the leading labels the remaining
differences are controlled by the two horizontal partitions. -/
section
abbrev Grid (p : ℕ) := Row 2 (ZMod p) ℝ

def point (f : Grid p) (a x : ZMod p) := f (Fin.cons a (Fin.cons x Fin.elim0))

structure Patch (n e : ℕ) (U : Vec r) (f : Grid p) where
  leading : ZMod p → Idx n
  tag : ZMod p → ZMod p → Idx n
  column : Idx n → ZMod p → ℝ
  last : ZMod p → Idx n → ℝ
  close : ∀ a x, IBox e U (point f a x - column (leading a) x - last a (tag a x))

omit [NeZero p] in
theorem patch {g f : Grid p} (hg : D 2 n g) (hf : ∀ x, IBox e U (f x - g x)) :
    Nonempty (Patch n e U f) := by
  obtain ⟨P,hP⟩ := Ordered.D_succ.mp hg
  choose i hi using hP
  choose Q hQ using fun a => Ordered.D_succ.mp (hi a)
  choose j hj using hQ
  refine ⟨⟨i,j,fun k x => P k (Fin.cons x Fin.elim0),fun a k => Q a k Fin.elim0,?_⟩⟩
  intro a x
  have h := Ordered.D_zero.mp (hj a x)
  change point g a x - P (i a) (Fin.cons x Fin.elim0) - Q a (j a x) Fin.elim0 = 0 at h
  have h' : IBox e U (point f a x - point g a x) := hf _
  convert h' using 1
  rw [sub_sub,sub_eq_zero] at h
  rw [sub_sub,h]

omit [NeZero p] in
theorem of_tag {f : Grid p} (h : tag (boxBalls e W) 2 n f) :
    Nonempty (Patch n (n+e) W f) := by
  obtain ⟨g,hg,hh⟩ := Coefficients.unpack h
  exact patch hg (fun x => Walks.from_radius (hh x) Nat.lt_two_pow_self.le)

omit [NeZero p] in
theorem Patch.pad {f : Grid p} (Q : Patch n e U f) (hn : n ≤ j) (he : e ≤ k) :
    Nonempty (Patch j k U f) := by
  refine ⟨⟨Batch.widen hn ∘ Q.leading,fun a => Batch.widen hn ∘ Q.tag a,
    Q.column ∘ Batch.shrink hn,fun a => Q.last a ∘ Batch.shrink hn,?_⟩⟩
  intro a x
  simp only [Function.comp_apply,Batch.shrink_widen]
  exact (Q.close a x).mono he

#print axioms patch
#print axioms of_tag
#print axioms Patch.pad
end

/-! Use one tagged representation per first-variable
defect and one per private row. The private progression and both
partitions are independent of the later stack tests. -/
section
structure Board (n e : ℕ) (W : Vec d) (f : ZMod p → Grid p) where
  row : ∀ a, chain (boxBalls e W) 2 n (f a)
  P : Idx n → Grid p
  reg : ∀ i, chain (boxBalls e W) 2 n (P i)
  key : ZMod p → ZMod p → Idx n
  debt : ∀ a b, Patch n (n+e) W (f a + f b - f (a+b) - P (key a b))

structure Private (s r : ℕ) (f : ZMod p → Grid p) where
  V : ZMod p → Vec r
  hit : ∀ a, Patch s s (V a) (f a)

omit [NeZero p] in
theorem board {F : Row 3 (ZMod p) ℝ} (h : chain (boxBalls e W) 3 n F) :
    Nonempty (Board n e W (slice F)) := by
  obtain ⟨hr,P,hp,ht⟩ := Coefficients.chain_succ.mp h
  choose i hi using ht
  exact ⟨⟨hr,P,hp,i,fun a b => (of_tag (hi a b)).some⟩⟩

theorem rows (A : ℕ) (ha : 1 ≤ A) :
    ∃ L C N : ℕ, 2 ≤ L ∧ 1 ≤ C ∧ ∀ {p n d e : ℕ} [NeZero p],
      N ≤ n → 2 ≤ n → d ≤ A*n^3 → e ≤ n → p ≤ 2^(n^2+1) →
      ∀ {W : Vec d} {f : ZMod p → Grid p}, Board n e W f →
      Nonempty (Private (L*n) (C*(1+d+n^2)) f) := by
  obtain ⟨L,C,N,_,hC,h⟩ := scalar A ha
  refine ⟨L+2,C,N,by omega,hC,?_⟩
  intro p n d e _ hN hn hd he hp W f B
  choose g V hg hv using fun a => h hN hn hd he hp (B.row a)
  have hL : L*n ≤ (L+2)*n := Nat.mul_le_mul_right _ (by omega)
  exact ⟨⟨V,fun a => ((patch (hg a) (hv a)).some.pad hL hL).some⟩⟩

#print axioms board
#print axioms rows
end

end Cyclic.Orders.Joint.Triplet
end
