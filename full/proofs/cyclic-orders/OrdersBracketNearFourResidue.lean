import OrdersBracketNearFourDiameter
import OrdersBracketNearFourSplitDefs

/-! Lift short sums of differences from a rectangular residue group.
The integer coordinates of a lifted path are bounded by the length
times the corresponding period, regardless of that period's size. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open Sharp (eps)
open scoped Classical
set_option autoImplicit false
variable {p r n A B : ℕ}

namespace ShortGrid

abbrev Coeff (r : ℕ) := Fin r → ℤ
abbrev Box (d : Fin r → ℕ) := ∀ i, ZMod (d i)

def reduce (d : Fin r → ℕ) : Coeff r →+ Box d where
  toFun z := fun i => z i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

def combine {V : Type} [AddCommGroup V] (β : Fin r → V) : Coeff r →+ V where
  toFun z := ∑ i, z i • β i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]

lemma combine_apply {V : Type} [AddCommGroup V] (β : Fin r → V) (z : Coeff r) :
    combine β z = ∑ i, z i • β i := rfl

variable {d : Fin r → ℕ} [∀ i, NeZero (d i)]

def rep (x : Box d) : Coeff r := fun i => (x i).val

lemma rep_reduce (x : Box d) : reduce d (rep x) = x :=
  funext fun i => by
    change (((x i).val:ℤ) : ZMod (d i)) = _
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]

lemma rep_sub (x y : Box d) (i : Fin r) : |(rep x - rep y) i| ≤ (d i:ℤ) := by
  have h₁ := ZMod.val_lt (x i)
  have h₂ := ZMod.val_lt (y i)
  rw [Pi.sub_apply,rep,rep,abs_le]
  omega

variable {I : Type} {tag : ZMod p → I} {Y : ZMod p → Vec r} {β : Fin r → Vec r}

structure AWord [NeZero p] (tag : ZMod p → I) (Y : ZMod p → Vec r)
    (N : ℕ) (v : Vec r) : Prop where
  witness : ∃ R : Formal (ZMod p), R.Valid tag ∧ R.length ≤ N ∧ R.eval Y = v

variable [NeZero p]

lemma AWord.zero (tag : ZMod p → I) (Y : ZMod p → Vec r) : AWord tag Y 0 0 :=
  ⟨0,Formal.valid_zero _,by simp,by simp⟩

lemma AWord.edge {x y : ZMod p} (ht : tag x = tag y) {v : Vec r} (h : Y x - Y y = v) :
    AWord tag Y 1 v :=
  ⟨Formal.edge x y,Formal.valid_edge ht,by simp,by rwa [Formal.eval_edge]⟩

lemma AWord.add {a b : ℕ} {u v : Vec r} (hx : AWord tag Y a u) (hy : AWord tag Y b v) :
    AWord tag Y (a+b) (u+v) := by
  obtain ⟨x,hvx,h₁,rfl⟩ := hx.witness
  obtain ⟨y,hvy,h₂,rfl⟩ := hy.witness
  exact ⟨x+y,hvx.add hvy,(Formal.length_add _ _).trans (Nat.add_le_add h₁ h₂),Formal.eval_add ..⟩

lemma AWord.mono {a b : ℕ} {u : Vec r} (hx : AWord tag Y a u) (h : a ≤ b) :
    AWord tag Y b u := by
  obtain ⟨x,hx,h₁,he⟩ := hx.witness
  exact ⟨x,hx,h₁.trans h,he⟩

lemma AWord.sum {v : Fin r → Vec r} {c : Coeff r} {N : ℕ}
    (hv : ∀ i, AWord tag Y 1 (v i)) (hc : ∀ i, |c i| ≤ (N:ℤ)) :
    AWord tag Y (r*N) (∑ i, c i • v i) := by
  choose R hR hl he using fun i => (hv i).witness
  refine ⟨∑ i, c i • R i,Formal.Valid.sum (fun _ _ => (hR _).zsmul _),?_,?_⟩
  · apply (Formal.length_sum _ _).trans
    have hb (i : Fin r) : Formal.length (c i • R i) ≤ N := by
      rw [Formal.length_zsmul]
      have ha : (c i).natAbs ≤ N := by
        exact_mod_cast ((Int.natCast_natAbs _).le.trans (hc i))
      exact (Nat.mul_le_mul ha (hl i)).trans_eq (Nat.mul_one _)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => hb i)
  rw [Formal.eval_sum]
  simp only [Formal.eval_zsmul,he]

lemma lift_path {S : Finset (Box d)}
    (h : ∀ x ∈ S, ∀ y ∈ S, AWord tag Y 1 (combine β (rep x - rep y)))
    (l : List (Pair S)) :
    ∃ z : Coeff r, reduce d z = value S l ∧
      (∀ i, |z i| ≤ (l.length:ℤ) * d i) ∧ AWord tag Y l.length (combine β z) := by
  induction l with
  | nil =>
    refine ⟨0, by simp [value],by simp,?_⟩
    rw [map_zero]
    exact AWord.zero _ _
  | cons e l ih =>
    obtain ⟨z,hz,hb,hw⟩ := ih
    refine ⟨rep e.1.val - rep e.2.val + z,?_,?_,?_⟩
    · rw [map_add,map_sub,rep_reduce,rep_reduce,hz,value_cons]
      rfl
    · intro i
      rw [Pi.add_apply,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ (d i:ℤ)]
      exact (abs_add_le _ _).trans (add_le_add (rep_sub _ _ _) (hb i))
    rw [map_add,List.length_cons,Nat.add_comm]
    exact (h _ e.1.property _ e.2.property).add hw

#print axioms AWord.sum
#print axioms lift_path
end ShortGrid
end Cyclic.Orders.NearFour
end
