import OrdersControlBasisChange

/-! The change of variables is triangular by weight with invertible
linear diagonal blocks. Solving one block per iteration also proves
that the inverse is integral and preserves weighted degree. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance.BasisChange
open Sharp.Vertical (pairing integral_sum integral_unit)
open Sharp.Balance (Word)
set_option autoImplicit false
variable {d k : ℕ} {G : Model d} (F : BasisChange G) {x y : Vec d}

lemma line_diff (h : G.Agree k x y) (i j : Fin d) (hj : G.w j ≤ k) :
    F.line i (x i) j - F.line i (y i) j = (x i - y i)*F.col i j := by
  by_cases hi : G.w i < k
  · rw [h i hi,sub_self,sub_self,zero_mul]
  rw [F.line_low i _ j (by omega),F.line_low i _ j (by omega),sub_mul]

lemma chunk_diff (h : G.Agree k x y) (m : ℕ) (j : Fin d) (hj : G.w j ≤ k) :
    F.chunk x m j - F.chunk y m j = F.B (trunc x m - trunc y m) j := by
  induction m generalizing j with
  | zero => simp [chunk]
  | succ m ih =>
    by_cases hm : m < d
    · let i : Fin d := ⟨m,hm⟩
      have ht : G.level k (trunc x m - trunc y m) := by
        intro a ha
        simp [trunc,h a ha]
      have hc : G.Agree k (F.chunk x m) (F.chunk y m) :=
        fun a ha => sub_eq_zero.mp ((ih a ha.le).trans (F.direct.level ht _ ha))
      have hl : G.Agree k (F.line i (x i)) (F.line i (y i)) := by
        intro a ha
        have he := F.line_diff h i a ha.le
        by_cases hi : G.w i < k
        · rw [h i hi]
        rw [F.col_level i a (by omega),mul_zero] at he
        exact sub_eq_zero.mp he
      have he := G.cross_congr (G.law j)
        (x := F.chunk x m) (x' := F.chunk y m)
        (y := F.line i (x i)) (y' := F.line i (y i))
        (fun a ha => hc a (ha.trans_le hj)) (fun a ha => hl a (ha.trans_le hj))
      have h₁ := F.line_diff h i j hj
      have h₂ := ih j hj
      rw [map_sub,Pi.sub_apply] at h₂
      unfold col at h₁
      dsimp only [i] at h₁ he
      simp only [chunk,dif_pos hm,trunc_succ _ m hm,map_sub,map_add,map_smul,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      linarith
    simp only [chunk,dif_neg hm,trunc_over _ (m+1) (by omega : d ≤ m+1)]
    simpa only [trunc_over _ m (by omega : d ≤ m)] using ih j hj

lemma encode_diff (h : G.Agree k x y) (j : Fin d) (hj : G.w j ≤ k) :
    F.encode x j - F.encode y j = F.B (x - y) j := by
  simpa only [trunc_all,encode] using F.chunk_diff h d j hj

lemma encode_injective : Function.Injective F.encode := by
  intro x y h
  have he (k : ℕ) : G.Agree k x y := by
    induction k with
    | zero => exact fun _ hi => by omega
    | succ k ih =>
      have hz : G.level (k+1) (F.B (x-y)) := by
        intro j hj
        rw [← F.encode_diff ih j (by omega),h,sub_self]
      have hx : G.level (k+1) (F.B.symm (F.B (x-y))) := F.inverse.level hz
      rw [F.B.symm_apply_apply] at hx
      exact fun i hi => sub_eq_zero.mp (hx i hi)
  exact funext fun j => he (G.step+1) j (Nat.lt_succ_of_le (G.degree j))

def iterate (z : Vec d) : ℕ → Vec d
  | 0 => 0
  | k+1 => iterate z k + F.B.symm (z - F.encode (iterate z k))

lemma iterate_agree (z : Vec d) (k : ℕ) : G.Agree k (F.encode (F.iterate z k)) z := by
  induction k with
  | zero => exact fun _ hi => by omega
  | succ k ih =>
    have hv : G.level k (z - F.encode (F.iterate z k)) := fun i hi => sub_eq_zero.mpr (ih i hi).symm
    have hs : G.Agree k (F.iterate z (k+1)) (F.iterate z k) :=
      fun i hi => by rw [iterate,Pi.add_apply];exact add_eq_left.mpr (F.inverse.level hv i hi)
    intro i hi
    have he := F.encode_diff hs i (by omega)
    have e : F.iterate z (k+1) - F.iterate z k =
        F.B.symm (z - F.encode (F.iterate z k)) := by rw [iterate,add_sub_cancel_left]
    rw [e,F.B.apply_symm_apply,Pi.sub_apply] at he
    exact sub_left_inj.mp he

def decode (z : Vec d) := F.iterate z (G.step+1)
@[simp] lemma encode_decode (z : Vec d) : F.encode (F.decode z) = z :=
  funext fun i => F.iterate_agree z (G.step+1) i (Nat.lt_succ_of_le (G.degree i))
@[simp] lemma decode_encode (z : Vec d) : F.decode (F.encode z) = z :=
  F.encode_injective (F.encode_decode _)
@[simp] lemma decode_zero : F.decode 0 = 0 := F.encode_injective (by simp)

lemma decode_integral {z : Vec d} (hz : integral z) : integral (F.decode z) := by
  suffices ∀ m, integral (F.iterate z m) from this (G.step+1)
  intro m
  induction m with
  | zero => exact integral_zero
  | succ m ih => exact integral_sum ih (F.inverse.1 _ (hz.sub (F.encode_integral ih)))

lemma decode_word {p : Vec d → Vec d → Vec d} (hp : G.WMap G.w p) :
    G.WMap G.w (fun x y => F.decode (p x y)) := by
  suffices ∀ m, G.WMap G.w (fun x y => F.iterate (p x y) m) from this (G.step+1)
  intro m
  induction m with
  | zero => exact .zero
  | succ m ih => exact ih.add (F.inverse.word (hp.sub (F.encode_word ih)))

#print axioms encode_diff
#print axioms encode_decode
#print axioms decode_integral
#print axioms decode_word
end Cyclic.Orders.Nil.Balance.BasisChange
