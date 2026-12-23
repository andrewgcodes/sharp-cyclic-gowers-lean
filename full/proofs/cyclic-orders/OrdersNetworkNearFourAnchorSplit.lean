import OrdersNetworkNearFourAnchorFreeze

/-! Correct the short-coordinate discrepancy on just the first word.
For a short axis one generates the whole multiple in a single call,
without making the word length proportional to the axis width. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {I J : Type} {p r l j a b q n : ℕ} [NeZero p] {Y : ZMod p → Vec r}

namespace AnchorRead
variable {G : GridSplit l j Y} {f : ZMod p → I} {g : ZMod p → J} {c : ℕ}

lemma real_split (hg : Generates G q c f) (hq : q ≤ 2^c) {v}
    (hv : WordSplit a G.T f g v) : WordSplit (a+c+3) Y f g (q • G.U v) := by
  obtain ⟨u,w,hu,hw,hl,hk,rfl⟩ := hv
  let z := Formal.eval (u+w) G.δ
  have hd : Formal.length (u+w) ≤ 2 * 2^a :=
    (Formal.length_add _ _).trans ((Nat.add_le_add hl hk).trans_eq (two_mul _).symm)
  have hb (i) : |z i| ≤ (↑(4*2^a:ℕ):ℤ) * G.M i := by
    apply (coordinate_bound G (u+w) i).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show 2*Formal.length (u+w) ≤ 4*2^a by omega)
  obtain ⟨s,hs,hl',he⟩ := hg _ (by change 0 < 4*2^a; positivity) z hb
  have hs' : s.length ≤ 4 * 2^(a+c) := by
    rw [pow_add,← mul_assoc];exact hl'
  have hbound {v : Formal (ZMod p)} (h : v.length ≤ 2^a) : Formal.length (q • v) ≤ 2^(a+c) := by
    rw [Formal.length_nsmul,pow_add,mul_comm]
    exact Nat.mul_le_mul h hq
  refine ⟨q • u - s,q • w,(hu.nsmul q).sub hs,hw.nsmul q,?_,?_,?_⟩
  · apply (Formal.length_sub _ _).trans
    have := hbound hl
    rw [pow_add _ _ 3];omega
  · exact (hbound hk).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Formal.eval_sub,Formal.eval_nsmul,Formal.eval_nsmul,sub_add_eq_add_sub,← smul_add,
    ← Formal.eval_add,coordinates,Formal.eval_add (f:=G.T),smul_add,he,add_sub_cancel_right]

lemma short_split (hg : Generates G q c f) (g : ZMod p → J) {D t : ℕ}
    (hd : 1 ≤ D) (hd' : D ≤ 2^b) (i : Fin r) (ht : t ≤ 2*D*G.M i) :
    WordSplit (b+1+c) Y f g (t • q • G.β i) := by
  let z : Fin r → ℤ := Pi.single i t
  have hz (l) : |z l| ≤ (↑(2*D:ℕ):ℤ) * G.M l := by
    by_cases he : l = i
    · subst l
      rw [show z i = (t:ℤ) from Pi.single_eq_same _ _,abs_of_nonneg (by positivity)]
      exact_mod_cast ht
    rw [show z l = 0 from Pi.single_eq_of_ne he _,abs_zero]
    positivity
  obtain ⟨w,hw,hl,he⟩ := hg _ (by omega) z hz
  refine ⟨w,0,hw,Formal.valid_zero _,?_,by rw [Formal.length_zero]; exact Nat.zero_le _,?_⟩
  · apply hl.trans
    rw [pow_add _ (b+1),pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd')
  · rw [Formal.eval_zero,add_zero,he,smul_comm t q]
    simp [z,Pi.single_apply,ite_smul]

#print axioms real_split
#print axioms short_split
end AnchorRead

end Cyclic.Orders.NearFour
end
